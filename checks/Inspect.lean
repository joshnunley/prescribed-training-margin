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
import Full.Limit
import Full.Cross
import Full.LogLik
import Full.LogLim
import Full.Over
import Full.Over2
import Full.Scalar
import Full.Mono
import Full.T2
import Full.Trans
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
import Full.Prop8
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
    `Full.Limit,
    `Full.Cross,
    `Full.LogLik,
    `Full.LogLim,
    `Full.Over,
    `Full.Over2,
    `Full.Scalar,
    `Full.Mono,
    `Full.T2,
    `Full.Trans,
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
    `Full.Prop8]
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
  unless files == wanted.size && files == 89 do
    throwError "Visited {files} project modules, expected 89"
  IO.println s!"PASS {files} modules, {count} entries, {found.size} distinct names, {proofs} theorem entries"
