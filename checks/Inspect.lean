import MarginCone
import MarginDiameter
import MarginCost
import MarginDual
import MarginRatio
import MarginEntropy
import MarginAxis
import MarginTransfer
import MarginEndpoint
import MarginCorrection
import MarginContract
import MarginBall
import MarginSlack
import MarginIteration
import MarginAdaptive
import MarginWitness
import Full.Gauss
import Full.Side
import Full.Info
import Full.Slope
import Full.Thermal
import Full.Overlap
import Full.Exper
import Full.Chain
import Full.Rows
import Full.Pair
import Full.Fresh
import Full.Mix
import Full.Approx
import Full.Convex
import Full.Path
import Full.Conc
import Full.Fluct
import Full.Same
import Full.Step
import Full.Prior
import Full.Ent
import Full.Smooth
import Full.Entropy
import Full.Law
import Full.Model
import Full.Scalar
import Full.Mono
import Full.T2
import Full.Trans
import Full.Dis
import Full.Limit
import Full.Cross
import Full.LogLik
import Full.LogLim
import Full.Over
import Full.Over2
import Full.Base
import Full.Cav
import Full.Score
import Full.Row1
import Full.Row2
import Full.Row3
import Full.Data
import Full.Array
import Full.Emp
import Full.Emp2
import Full.Emp3
import Full.Op
import Full.Tan
import Full.Tan2
import Full.Tan3
import Full.Tan4
import Full.Tan5
import Full.Eig
import Full.Lip
import Full.Sec
import Full.Sec2
import Full.Quad
import Full.Pol
import Full.Bump
import Full.Shell
import Full.Neg
import Full.Null
import Full.Val
import Full.Val2
import Full.Coup
import Full.Val3
import Full.Val4
import Full.Lists
import Full.Val5
import Full.Gib
import Full.Ind
import Full.Aux1
import Full.Tau
import Full.Tau2
import Full.Spl
import Full.Tau3
import Full.Dat1
import Full.Lim1
import Full.Lim2
import Full.Cmp1
import Full.Cmp2
import Full.Cmp3
import Full.Cmp4
import Full.Cmp5
import Full.Cmp6
import Full.Cmp7
import Full.Scl
import Full.Tg1
import Full.Tg2
import Full.Cpg
import Full.Ref1
import Full.Ref2
import Full.Ref3
import Full.Ref4
import Full.Fin1
import Full.Fin2
import Full.Fin3
import Full.Fin4
import Full.Fin5
import Full.Fin6
import Full.Fin7
import Full.Jl
import Full.Coarse
import Full.Stab
import Full.Flag
import Full.Mst
import Full.Axs
import Full.Axs2
import Full.Apx1
import Full.Apx2
import Full.Apx3
import Full.Apx4
import Full.Apx5
import Full.Apx6
import Full.Glue
import Full.Nu1
import Full.Nu2
import Full.Nu3
import Full.Nu4
import Full.Refg
import Full.Gen1
import Full.Gen2
import Full.Gen3
import Full.Grw
import Full.Tvr
import Full.Tst
import Full.Trg
import Full.Cap
import Full.Sym
import Full.Ovz
import Full.Rem
import Full.Top
import Full.Flip
import Full.Axf
import Full.Axl
import Full.Rep
import Full.Zer
import Full.Rep0
import Full.Main1
import Full.Cm
import Full.Gor1
import Full.Gor2
import Full.Gor3
import Full.Gor4
import Full.Lln
import Full.Cst
import Full.Geo1
import Full.Geo2
import Full.Geo3
import Full.Geo4
import Full.Ra1
import Full.Ra2
import Full.Thm1
import Full.Ra3
import Full.Ra4
import Full.Rb1
import Full.Rb2
import Full.Rb3
import Full.Fs1
import Full.Theorem1
import Full.Tr1
import Full.Tr2
import Full.Tr3
import Full.Mo1
import Full.Mo2
import Full.Mo3
import Full.Rk1
import Full.Dg1
import Full.Th2a
import Full.Th2b
import Full.Lab1
import Full.Lab2
import Full.Lab3
import Full.Lab4
import Full.Lab5
import Full.End1
import Full.End2
import Full.End3
import Full.Sft
import Full.Qd1
import Full.Qd2
import Full.Qd3
import Full.Qd4
import Full.Rk2
import Full.Eg1
import Full.Orc1
import Full.Orc2
import Full.Orc3
import Full.Orc4
import Full.Orc5
import Full.Orc6
import Full.Orc7
import Full.Orc8
import Full.Orc9
import Full.Eg2
import Full.Eg3
import Full.Eg4
import Full.Lab6
import Full.Theorem2
import Full.Theorem3
import Full.Corollary4
import Full.Exs1
import Full.Exs2
import Full.Exs3
import Full.Nm1
import Full.Nm2
import Full.Nm3
import Full.Nm4
import Full.Nm5
import Full.Nm6
import Full.NormalIntegral
import Full.Str1
import Full.Str2
import Full.Str3
import Full.Str4
import Full.Str5
import Full.Corollary5
import Full.Prop8
import Full.Un1
import Full.Un2
import Full.Un3
import Full.Un4
import Full.Un5
import Full.Un6
import Full.Un7
import Full.Un8
import Full.Un9
import Full.Un10
import Full.Un11
import Full.Un12
import Full.Un13
import Full.Un14
import Full.Theorem6
import Lean.Util.CollectAxioms
open Lean
set_option maxHeartbeats 100000000 in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let wanted : Std.HashSet Name := Std.HashSet.ofList [
    `MarginCone,
    `MarginDiameter,
    `MarginCost,
    `MarginDual,
    `MarginRatio,
    `MarginEntropy,
    `MarginAxis,
    `MarginTransfer,
    `MarginEndpoint,
    `MarginCorrection,
    `MarginContract,
    `MarginBall,
    `MarginSlack,
    `MarginIteration,
    `MarginAdaptive,
    `MarginWitness,
    `Full.Gauss,
    `Full.Side,
    `Full.Info,
    `Full.Slope,
    `Full.Thermal,
    `Full.Overlap,
    `Full.Exper,
    `Full.Chain,
    `Full.Rows,
    `Full.Pair,
    `Full.Fresh,
    `Full.Mix,
    `Full.Approx,
    `Full.Convex,
    `Full.Path,
    `Full.Conc,
    `Full.Fluct,
    `Full.Same,
    `Full.Step,
    `Full.Prior,
    `Full.Ent,
    `Full.Smooth,
    `Full.Entropy,
    `Full.Law,
    `Full.Model,
    `Full.Scalar,
    `Full.Mono,
    `Full.T2,
    `Full.Trans,
    `Full.Dis,
    `Full.Limit,
    `Full.Cross,
    `Full.LogLik,
    `Full.LogLim,
    `Full.Over,
    `Full.Over2,
    `Full.Base,
    `Full.Cav,
    `Full.Score,
    `Full.Row1,
    `Full.Row2,
    `Full.Row3,
    `Full.Data,
    `Full.Array,
    `Full.Emp,
    `Full.Emp2,
    `Full.Emp3,
    `Full.Op,
    `Full.Tan,
    `Full.Tan2,
    `Full.Tan3,
    `Full.Tan4,
    `Full.Tan5,
    `Full.Eig,
    `Full.Lip,
    `Full.Sec,
    `Full.Sec2,
    `Full.Quad,
    `Full.Pol,
    `Full.Bump,
    `Full.Shell,
    `Full.Neg,
    `Full.Null,
    `Full.Val,
    `Full.Val2,
    `Full.Coup,
    `Full.Val3,
    `Full.Val4,
    `Full.Lists,
    `Full.Val5,
    `Full.Gib,
    `Full.Ind,
    `Full.Aux1,
    `Full.Tau,
    `Full.Tau2,
    `Full.Spl,
    `Full.Tau3,
    `Full.Dat1,
    `Full.Lim1,
    `Full.Lim2,
    `Full.Cmp1,
    `Full.Cmp2,
    `Full.Cmp3,
    `Full.Cmp4,
    `Full.Cmp5,
    `Full.Cmp6,
    `Full.Cmp7,
    `Full.Scl,
    `Full.Tg1,
    `Full.Tg2,
    `Full.Cpg,
    `Full.Ref1,
    `Full.Ref2,
    `Full.Ref3,
    `Full.Ref4,
    `Full.Fin1,
    `Full.Fin2,
    `Full.Fin3,
    `Full.Fin4,
    `Full.Fin5,
    `Full.Fin6,
    `Full.Fin7,
    `Full.Jl,
    `Full.Coarse,
    `Full.Stab,
    `Full.Flag,
    `Full.Mst,
    `Full.Axs,
    `Full.Axs2,
    `Full.Apx1,
    `Full.Apx2,
    `Full.Apx3,
    `Full.Apx4,
    `Full.Apx5,
    `Full.Apx6,
    `Full.Glue,
    `Full.Nu1,
    `Full.Nu2,
    `Full.Nu3,
    `Full.Nu4,
    `Full.Refg,
    `Full.Gen1,
    `Full.Gen2,
    `Full.Gen3,
    `Full.Grw,
    `Full.Tvr,
    `Full.Tst,
    `Full.Trg,
    `Full.Cap,
    `Full.Sym,
    `Full.Ovz,
    `Full.Rem,
    `Full.Top,
    `Full.Flip,
    `Full.Axf,
    `Full.Axl,
    `Full.Rep,
    `Full.Zer,
    `Full.Rep0,
    `Full.Main1,
    `Full.Cm,
    `Full.Gor1,
    `Full.Gor2,
    `Full.Gor3,
    `Full.Gor4,
    `Full.Lln,
    `Full.Cst,
    `Full.Geo1,
    `Full.Geo2,
    `Full.Geo3,
    `Full.Geo4,
    `Full.Ra1,
    `Full.Ra2,
    `Full.Thm1,
    `Full.Ra3,
    `Full.Ra4,
    `Full.Rb1,
    `Full.Rb2,
    `Full.Rb3,
    `Full.Fs1,
    `Full.Theorem1,
    `Full.Tr1,
    `Full.Tr2,
    `Full.Tr3,
    `Full.Mo1,
    `Full.Mo2,
    `Full.Mo3,
    `Full.Rk1,
    `Full.Dg1,
    `Full.Th2a,
    `Full.Th2b,
    `Full.Lab1,
    `Full.Lab2,
    `Full.Lab3,
    `Full.Lab4,
    `Full.Lab5,
    `Full.End1,
    `Full.End2,
    `Full.End3,
    `Full.Sft,
    `Full.Qd1,
    `Full.Qd2,
    `Full.Qd3,
    `Full.Qd4,
    `Full.Rk2,
    `Full.Eg1,
    `Full.Orc1,
    `Full.Orc2,
    `Full.Orc3,
    `Full.Orc4,
    `Full.Orc5,
    `Full.Orc6,
    `Full.Orc7,
    `Full.Orc8,
    `Full.Orc9,
    `Full.Eg2,
    `Full.Eg3,
    `Full.Eg4,
    `Full.Lab6,
    `Full.Theorem2,
    `Full.Theorem3,
    `Full.Corollary4,
    `Full.Exs1,
    `Full.Exs2,
    `Full.Exs3,
    `Full.Nm1,
    `Full.Nm2,
    `Full.Nm3,
    `Full.Nm4,
    `Full.Nm5,
    `Full.Nm6,
    `Full.NormalIntegral,
    `Full.Str1,
    `Full.Str2,
    `Full.Str3,
    `Full.Str4,
    `Full.Str5,
    `Full.Corollary5,
    `Full.Prop8,
    `Full.Un1,
    `Full.Un2,
    `Full.Un3,
    `Full.Un4,
    `Full.Un5,
    `Full.Un6,
    `Full.Un7,
    `Full.Un8,
    `Full.Un9,
    `Full.Un10,
    `Full.Un11,
    `Full.Un12,
    `Full.Un13,
    `Full.Un14,
    `Full.Theorem6]
  let allowed : Std.HashSet Name := Std.HashSet.ofList [`propext, `Classical.choice, `Quot.sound]
  let mut files := 0
  let mut count := 0
  let mut proofs := 0
  let mut found : Std.HashSet Name := {}
  for i in [:mods.size] do
    let modName := mods[i]!
    if wanted.contains modName then
      files := files + 1
      let entries := env.header.moduleData[i]!.constants
      IO.println s!"MODULE {modName} {entries.size}"
      for ci in entries do
        let n := ci.name
        if let .axiomInfo _ := ci then throwError "Project axiom {n}"
        let deps ← collectAxioms n
        for dep in deps do
          unless allowed.contains dep do
            throwError "Unexpected axiom {dep} in {modName}.{n}"
        count := count + 1
        if ci.isTheorem then proofs := proofs + 1
        if found.contains n then
          let some resolved := env.find? n | throwError "Missing constant {n}"
          if resolved.type != ci.type then throwError "Unequal types for {n}"
          -- Generated equations can be recorded by more than one file.
          -- Check references of each additional body as well as the resolved name.
          for ref in ci.getUsedConstantsAsSet do
            for dep in (← collectAxioms ref) do
              unless allowed.contains dep do
                throwError "Unexpected axiom {dep} via {ref} in {modName}.{n}"
          IO.println s!"SHARED {modName} {n}"
        found := found.insert n
        let kind := if ci.isTheorem then "proof" else "other"
        IO.println s!"CHECK {modName} {kind} {n} | {String.intercalate " " (deps.toList.map toString)}"
  unless files == wanted.size && files == 250 do
    throwError "Visited {files} project modules, expected 250"
  IO.println s!"PASS {files} modules, {count} entries, {found.size} distinct names, {proofs} theorem entries"
