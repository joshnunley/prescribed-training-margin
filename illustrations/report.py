"""Read saved or regenerated observations using only Python's standard library."""
from collections import Counter
import csv
import math
from pathlib import Path
import statistics as stats
import sys


def need(ok, what):
    if not ok:
        raise ValueError(what)


def rows(folder, name):
    with (folder/(name+".csv")).open(newline="") as f:
        return list(csv.DictReader(f))


def summary(values):
    return f"{100*stats.mean(values):.2f} ({100*stats.stdev(values)/math.sqrt(len(values)):.2f})"


def inspect(folder):
    known = rows(folder, "samples")
    observed = rows(folder, "observed")
    fams = ("location","flips")
    target = (["20.68 (0.04)","22.13 (0.09)","22.31 (0.09)","28.32 (0.15)",
               "6.19 (0.10)","6.01 (0.10)"],
              ["29.15 (0.13)","30.71 (0.17)","31.17 (0.18)","34.30 (0.20)",
               "3.59 (0.10)","3.13 (0.12)"])
    keys = {(f,str(i)) for i in range(32) for f in fams}
    labels = ["predict","0.0001","0.05","0.12","0.25","0.5","1.0","svm"]
    seen = Counter((r["family"],r["rep"],r["rule"]) for r in known)
    need(seen == Counter((f,i,m) for f,i in keys for m in labels), "QP indices")
    need(Counter((r["family"],r["rep"]) for r in observed) == Counter(keys), "estimated indices")
    for r in known+observed:
        need(r["n"] == "1024" and r["d"] == "512", "aspect")
        if r.get("rule") != "predict":
            need(float(r["margin"]) > 0, "training margin")
        need(0 <= float(r["max_violation"]) < 6.e-7 and
             0 <= float(r["dual_slack"]) < 5.e-5, "projection residual")
        if "cosine" in r:
            c = float(r["cosine"])
            risk = (.5*math.erfc(c/math.sqrt(2)) if r["family"] == "location"
                    else .1+.8*math.acos(c)/math.pi)
            need(abs(risk-float(r["risk"])) < 1.e-12, "analytic conditional risk")
    for family, expected in zip(fams,target):
        def values(table, rule, field="risk"):
            data = {int(r["rep"]):float(r[field]) for r in table
                    if r["family"]==family and r.get("rule")==rule}
            return [data[i] for i in range(32)]
        pred, qp, svm = [values(known,k) for k in ("predict","0.0001","svm")]
        est = values(observed,None,"fit")
        gains = [[x-y for x,y in zip(svm,v)] for v in (qp,est)]
        numbers = [summary(v) for v in [pred,qp,est,svm]+gains]
        need(numbers == expected, "table or paired gains " + str(numbers))
        print(family,*numbers)
    for name, successes in [("paired",[0,0,0,0]),("small",[32,0,21,0])]:
        checks = rows(folder,name)
        groups = [(f,k) for f,near in zip(fams,(.31,.20)) for k in (0.,near)]
        need(Counter((r["family"],float(r["kappa"]),r["rep"]) for r in checks) ==
             Counter((f,k,str(i)) for f,k in groups for i in range(32)), "target or sample index")
        counts, caps = [], []
        for f,k in groups:
            subset = [r for r in checks if r["family"]==f and float(r["kappa"])==k]
            counts.append(sum(int(r["success"]) for r in subset))
            caps.append(sum(float(r["upper"]) < k+float(r["delta"])/2 for r in subset))
        for r in checks:
            delta = 7**(-1/8) if name=="paired" else 1/32
            need(abs(float(r["delta"])-delta)<1.e-14 and abs(float(r["threshold"])-delta/64)<1.e-15, "buffer scaling")
            hit = float(r["residual"]) < float(r["threshold"])
            need(int(r["success"])==int(hit), "inconsistent stop")
            need(0 <= int(r["accepted"]) <= int(r["trials"]) <= 49, "trial count")
            need(hit or int(r["trials"])==49, "premature failure")
        need(counts == successes, "first-order diagnostic counts")
        if name=="paired":
            need(caps[::2]==[31,32], "weight diagnostic")
        print(name,"success counts",counts,"bounds below stop requirement",caps)
    stopping = rows(folder,"stopping")
    groups = [(f,k) for f,near in zip(fams,(.31,.20)) for k in (0.,.1,near)]
    expected = [[32,32,32,32],[3,32,32,32],[0,2,5,13],
                [21,32,32,32],[0,23,28,32],[0,0,7,14]]
    indexed = {(r["family"],float(r["kappa"]),int(r["rep"]),r["test"]):r for r in stopping}
    tests = ("norm","direct")
    need(len(indexed)==len(stopping) and set(indexed)==
         {(f,k,i,t) for f,k in groups for i in range(32) for t in tests}, "stopping coverage")
    chosen = {(r["family"],int(r["rep"])):int(r["iteration"]) for r in observed}
    small = {(r["family"],float(r["kappa"]),int(r["rep"])):r for r in rows(folder,"small")}
    for (f,k),counts in zip(groups,expected):
        hits = Counter()
        for i in range(32):
            times = []
            for test in tests:
                r = indexed[f,k,i,test]
                trials, ok = int(r["trials"]), int(r["success"])
                thr, res = float(r["threshold"]), float(r["residual"])
                need(int(r["chosen"])==chosen[f,i] and float(r["delta"])==1/32, "direction or buffer")
                need(0<=int(r["accepted"])<=trials<=343 and (ok or trials==343), "stopping trials")
                need(int(r["products"])==35+2*trials+ok, "matrix product accounting")
                need(math.isfinite(res) and res>=0 and ok==int(res<thr), "exit condition")
                if test=="norm":
                    need(thr==1/2048, "norm threshold")
                    earlier = small.get((f,k,i))
                    if earlier:
                        need(int(earlier["success"])==int(ok and trials<=49) and
                             int(earlier["trials"])==min(49,trials), "old trajectory")
                else:
                    need(1/1024-1.e-14<=thr<=(1/32+k)/32+1.e-14, "direct threshold")
                if ok:
                    need(float(r["margin"])>k+(1/64 if test=="norm" else 0), "strict margin")
                    for cap in (49,343):
                        hits[cap,test] += trials<=cap
                else:
                    need(r["margin"]=="", "unverified margin")
                times.append(trials if ok else math.inf)
            need(times[1]<=times[0], "direct test later than norm test")
        actual = [hits[c,t] for c in (49,343) for t in tests]
        need(actual==counts, "stopping counts")
        print(f,k,"norm/direct at 49 and 343 trials",actual)
    diag = rows(folder,"diagnostic")
    families = fams + ("threshold","logistic","probit")
    need(Counter((r["family"],int(r["d"])) for r in diag) ==
         Counter((f,d) for f in families for d in (512,4096)), "five model coverage")
    for r in diag:
        ok = int(r["d"])==4096
        need(int(r["success"])==int(ok), "five model test")
        if ok:
            need(float(r["margin"]) > float(r["kappa"])+float(r["delta"])/2, "normalized margin")
    print("Illustrations only. Table, paired gains and diagnostic counts agree.")


if __name__ == "__main__":
    inspect(Path(sys.argv[1]))
