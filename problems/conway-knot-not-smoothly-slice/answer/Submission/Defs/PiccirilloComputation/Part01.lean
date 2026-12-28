import ChallengeDeps
import Mathlib
import Submission.Defs.Shared.Part

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

def khPortColor (csign : List Bool) (p : ℕ) : Bool :=
  csign.getD (p / 4) false == (p % 2 == 0)


def khColoredPortArcs (D : PlanarDiagram) (csign : List Bool) (col : Bool) : List ℕ :=
  (List.zip D csign).flatMap (fun (c, s) =>
    if s == col then [c.1, c.2.2.1] else [c.2.1, c.2.2.2.1])


def isCheckerboardColoredBool (D : PlanarDiagram) (csign : List Bool) : Bool :=
  let n := D.length
  let req := (List.range (2 * n)).map (fun k => k + 1)
  Nat.ble 1 n &&
  (csign.length == n) &&
  (sortNatList (khColoredPortArcs D csign true) == req) &&
  (sortNatList (khColoredPortArcs D csign false) == req)


def piccirilloCrossingSigns : List Bool :=
  [false, true, true, true, false, false, true, false, false, true,
   false, false, false, true, false, false, false, true, true, true,
   true, false, true, true, true, false, false, false, false, false,
   true, true, true, false, false, true, false, true, true, true,
   false, true, true, true, true, false, true, false, false, true,
   true, false, false, true, true]


def khEdgeCoeffInt (D : PlanarDiagram) (g g' : LeeGen) (r : ℕ) : ℤ :=
  let n := D.length
  let v := g.1
  let f := g.2
  if v.getD r false then 0
  else
    let v' := v.set r true
    let sgn := koszulSignInt v r
    let p0 := 4 * r
    let p1 := 4 * r + 1
    let p2 := 4 * r + 2
    let b0 := f.getD p0 false
    let b2 := f.getD p2 false
    if !sameCircleFlat D v p0 p2 then
      if b0 || b2 then
        let cm := circleOfFlat D v' p0
        let fout := setCircleLabelFlat n cm (b0 && b2) f
        if g' == (v', fout) then sgn else 0
      else 0
    else
      let c1 := circleOfFlat D v' p0
      let c2 := circleOfFlat D v' p1
      if b0 then
        let fout1 := setCircleLabelFlat n c1 true (setCircleLabelFlat n c2 false f)
        let fout2 := setCircleLabelFlat n c1 false (setCircleLabelFlat n c2 true f)
        (if g' == (v', fout1) then sgn else 0) + (if g' == (v', fout2) then sgn else 0)
      else
        let fout1 := setCircleLabelFlat n c1 false (setCircleLabelFlat n c2 false f)
        if g' == (v', fout1) then sgn else 0


def leePerturbEdgeCoeffInt (D : PlanarDiagram) (g g' : LeeGen) (r : ℕ) : ℤ :=
  let n := D.length
  let v := g.1
  let f := g.2
  if v.getD r false then 0
  else
    let v' := v.set r true
    let sgn := koszulSignInt v r
    let p0 := 4 * r
    let p1 := 4 * r + 1
    let p2 := 4 * r + 2
    let b0 := f.getD p0 false
    let b2 := f.getD p2 false
    if !sameCircleFlat D v p0 p2 then
      if !b0 && !b2 then
        let cm := circleOfFlat D v' p0
        let fout := setCircleLabelFlat n cm true f
        if g' == (v', fout) then sgn else 0
      else 0
    else
      if !b0 then
        let c1 := circleOfFlat D v' p0
        let c2 := circleOfFlat D v' p1
        let fout2 := setCircleLabelFlat n c1 true (setCircleLabelFlat n c2 true f)
        if g' == (v', fout2) then sgn else 0
      else 0


def khDiffCoeffInt (D : PlanarDiagram) (g g' : LeeGen) : ℤ :=
  if isValidLeeGen D g then
    ((List.range D.length).map (fun r => khEdgeCoeffInt D g g' r)).sum
  else 0


def leePerturbCoeffInt (D : PlanarDiagram) (g g' : LeeGen) : ℤ :=
  if isValidLeeGen D g then
    ((List.range D.length).map (fun r => leePerturbEdgeCoeffInt D g g' r)).sum
  else 0


def khDiff (D : PlanarDiagram) (z : LeeGen → ℚ) : LeeGen → ℚ :=
  fun g' =>
    if (allValidLeeGens D).contains g' then
      ((allValidLeeGens D).map (fun g => z g * (khDiffCoeffInt D g g' : ℚ))).sum
    else 0


def leePerturb (D : PlanarDiagram) (z : LeeGen → ℚ) : LeeGen → ℚ :=
  fun g' =>
    if (allValidLeeGens D).contains g' then
      ((allValidLeeGens D).map (fun g => z g * (leePerturbCoeffInt D g g' : ℚ))).sum
    else 0


def IsKhChain (D : PlanarDiagram) (i q : ℤ) (x : LeeGen → ℚ) : Prop :=
  ∀ g : LeeGen, x g ≠ 0 →
    (allValidLeeGens D).contains g = true ∧
    leeHomGrading D g.1 = i ∧
    leeQuantumGrading D g = q


def HasNonzeroKhClass (D : PlanarDiagram) (i q : ℤ) : Prop :=
  ∃ x : LeeGen → ℚ,
    IsKhChain D i q x ∧
    khDiff D x = 0 ∧
    ¬ ∃ y : LeeGen → ℚ, IsKhChain D (i - 1) q y ∧ khDiff D y = x


def IsExactKhAt (D : PlanarDiagram) (i q : ℤ) : Prop :=
  ∀ w : LeeGen → ℚ,
    IsKhChain D i q w →
    khDiff D w = 0 →
    ∃ u : LeeGen → ℚ, IsKhChain D (i - 1) q u ∧ khDiff D u = w


def khIntNonneg : ℤ → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false


def khIntLe (a b : ℤ) : Bool :=
  khIntNonneg (b - a)


def khIntEq (a b : ℤ) : Bool :=
  match a - b with
  | Int.ofNat 0 => true
  | _ => false


def khIntEven : ℤ → Bool
  | Int.ofNat n => Nat.beq (n &&& 1) 0
  | Int.negSucc n => Nat.beq (n &&& 1) 1


def khEncodeInt : ℤ → ℕ
  | Int.ofNat n => n <<< 1
  | Int.negSucc n => (n <<< 1) + 1


def khDedupSortedNat : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
      if Nat.beq x y then khDedupSortedNat (y :: rest)
      else x :: khDedupSortedNat (y :: rest)


def khInsertPairNat (p : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [p]
  | q :: qs =>
      let le := if Nat.beq p.1 q.1 then Nat.ble p.2 q.2 else Nat.ble p.1 q.1
      if le then p :: q :: qs else q :: khInsertPairNat p qs


def khSortPairsNat : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: ps => khInsertPairNat p (khSortPairsNat ps)


def khFracZero : KhFrac := (true, 0, 1)

def khFracOne : KhFrac := (true, 1, 1)

def khFracNegOne : KhFrac := (false, 1, 1)


def khFracIsZero (q : KhFrac) : Bool :=
  Nat.beq q.2.1 0


def khFracNormSigned (pos : Bool) (n d : ℕ) : KhFrac :=
  if Nat.beq n 0 || Nat.beq d 0 then khFracZero
  else if Nat.beq d 1 then (pos, n, 1)
  else
    let g := Nat.gcd n d
    if Nat.beq g 1 then (pos, n, d)
    else (pos, n / g, d / g)


def khFracAdd (a b : KhFrac) : KhFrac :=
  if Nat.beq a.2.1 0 then b
  else if Nat.beq b.2.1 0 then a
  else
    let (pa, na, da) := a
    let (pb, nb, db) := b
    let (m1, m2, d) :=
      if Nat.beq da db then (na, nb, da)
      else (na * db, nb * da, da * db)
    if Bool.beq pa pb then khFracNormSigned pa (m1 + m2) d
    else if Nat.beq m1 m2 then khFracZero
    else if Nat.ble m2 m1 then khFracNormSigned pa (m1 - m2) d
    else khFracNormSigned pb (m2 - m1) d


def khFracMul (a b : KhFrac) : KhFrac :=
  if Nat.beq a.2.1 0 || Nat.beq b.2.1 0 then khFracZero
  else khFracNormSigned (Bool.beq a.1 b.1) (a.2.1 * b.2.1) (a.2.2 * b.2.2)


def khFracNeg (a : KhFrac) : KhFrac :=
  if Nat.beq a.2.1 0 then khFracZero else (!a.1, a.2.1, a.2.2)


def khFracInv (a : KhFrac) : KhFrac :=
  if Nat.beq a.2.1 0 then khFracZero else (a.1, a.2.2, a.2.1)


def khFracToRat (a : KhFrac) : ℚ :=
  if a.1 then (a.2.1 : ℚ) / (a.2.2 : ℚ) else -((a.2.1 : ℚ) / (a.2.2 : ℚ))


def khTrieIsEmpty {α : Type} : KhNatTrie α → Bool
  | .empty => true
  | .node none l r => khTrieIsEmpty l && khTrieIsEmpty r
  | .node (some _) _ _ => false


def khTrieMkNode {α : Type} (v : Option α) (l r : KhNatTrie α) : KhNatTrie α :=
  match v, l, r with
  | none, .empty, .empty => .empty
  | _, _, _ => .node v l r


def khTrieGet {α : Type} : KhNatTrie α → ℕ → Option α
  | .empty, _ => none
  | .node v l r, k =>
      if Nat.beq k 0 then v
      else if Nat.beq (k &&& 1) 0 then khTrieGet l (k >>> 1)
      else khTrieGet r (k >>> 1)


def khTrieSetAux {α : Type} : ℕ → KhNatTrie α → ℕ → Option α → KhNatTrie α
  | 0, t, _, _ => t
  | _ + 1, .empty, 0, none => .empty
  | _ + 1, .empty, 0, some v => .node (some v) .empty .empty
  | fuel + 1, .empty, k, some v =>
      if Nat.beq (k &&& 1) 0 then
        khTrieMkNode none (khTrieSetAux fuel .empty (k >>> 1) (some v)) .empty
      else
        khTrieMkNode none .empty (khTrieSetAux fuel .empty (k >>> 1) (some v))
  | _ + 1, .empty, _, none => .empty
  | _ + 1, .node _ l r, 0, v => khTrieMkNode v l r
  | fuel + 1, .node v l r, k, val =>
      if Nat.beq (k &&& 1) 0 then
        khTrieMkNode v (khTrieSetAux fuel l (k >>> 1) val) r
      else
        khTrieMkNode v l (khTrieSetAux fuel r (k >>> 1) val)


def khTrieSet {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α) : KhNatTrie α :=
  khTrieSetAux (k + 1) t k val


def khTrieToListAux {α : Type} : KhNatTrie α → ℕ → ℕ → List (ℕ × α) → List (ℕ × α)
  | .empty, _, _, acc => acc
  | .node v l r, base, mult, acc =>
      let accR := khTrieToListAux r (base + mult) (mult <<< 1) acc
      let accL := khTrieToListAux l base (mult <<< 1) accR
      match v with
      | some x => (base, x) :: accL
      | none => accL


def khTrieToList {α : Type} (t : KhNatTrie α) : List (ℕ × α) :=
  khTrieToListAux t 0 1 []


def khTrieGet2 {α : Type} (t : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ) : Option α :=
  match khTrieGet t k1 with
  | none => none
  | some t2 => khTrieGet t2 k2


def khTrieSet2 {α : Type} (t : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ) (val : Option α) :
    KhNatTrie (KhNatTrie α) :=
  let t2 := khTrieSet ((khTrieGet t k1).getD .empty) k2 val
  khTrieSet t k1 (if khTrieIsEmpty t2 then none else some t2)


def khTrieGet4 {α : Type} (t : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie α))))
    (k1 k2 k3 k4 : ℕ) : Option α :=
  match khTrieGet2 t k1 k2 with
  | none => none
  | some t3 => khTrieGet2 t3 k3 k4


def khTrieSet4 {α : Type} (t : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie α))))
    (k1 k2 k3 k4 : ℕ) (val : Option α) :
    KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie α))) :=
  let sub := (khTrieGet2 t k1 k2).getD .empty
  let sub' := khTrieSet2 sub k3 k4 val
  khTrieSet2 t k1 k2 (if khTrieIsEmpty sub' then none else some sub')


def khMatchingEq : KhMatching → KhMatching → Bool
  | [], [] => true
  | (a1, a2) :: as, (b1, b2) :: bs =>
      Nat.beq a1 b1 && Nat.beq a2 b2 && khMatchingEq as bs
  | _, _ => false


def khNatMem (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else khNatMem x ys


def khPartner (M : KhMatching) (x : ℕ) : ℕ :=
  match M.find? (fun p => Nat.beq p.1 x || Nat.beq p.2 x) with
  | some (u, v) => if Nat.beq u x then v else u
  | none => x


def khTraceCycleAux (M0 M1 : KhMatching) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | fuel + 1, cur, acc =>
      if khNatMem cur acc then acc
      else
        let nxt := khPartner M0 cur
        let acc' := cur :: nxt :: acc
        khTraceCycleAux M0 M1 fuel (khPartner M1 nxt) acc'


def khCyclesOfMatchings (M0 M1 : KhMatching) : List (List ℕ) :=
  let pts := sortNatList (M0.flatMap (fun p => [p.1, p.2]))
  let (_, cycs) := pts.foldl (fun (vis, acc) p =>
    if khNatMem p vis then (vis, acc)
    else
      let c := sortNatList (khTraceCycleAux M0 M1 (pts.length + 1) p [])
      (vis ++ c, acc ++ [c])) ([], [])
  cycs


def khCycleIdxOfPt (cycs : List (List ℕ)) (p : ℕ) : ℕ :=
  ((List.range cycs.length).find? (fun i => khNatMem p (cycs.getD i []))).getD 0


def khUfFindAux (parent : List ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x =>
      let px := parent.getD x x
      if Nat.beq px x then x else khUfFindAux parent fuel px


def khUfUnion (parent : List ℕ) (x y : ℕ) : List ℕ :=
  let n := parent.length
  let rx := khUfFindAux parent n x
  let ry := khUfFindAux parent n y
  if Nat.beq rx ry then parent else parent.set rx ry


def khPopcountAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
      if Nat.beq n 0 then 0 else (n &&& 1) + khPopcountAux fuel (n >>> 1)


def khPopcount (n : ℕ) : ℕ := khPopcountAux n n


def khTestBit (m i : ℕ) : Bool :=
  Nat.beq ((m >>> i) &&& 1) 1


def khSumNatList : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + khSumNatList xs


def khEvalSurfaceComps (nVerts : ℕ) (parent : List ℕ) (dotsInit : List ℕ)
    (edges : List ℕ) (outRoots : List ℕ) : List (ℕ × ℕ) :=
  let vRoot : List ℕ := (List.range nVerts).map (fun v => khUfFindAux parent nVerts v)
  let roots := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
  roots.foldl (fun res r =>
    if res.isEmpty then []
    else
      let vVerts := (List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)
      let vCnt : ℕ := vVerts.length
      let dSum : ℕ := khSumNatList (vVerts.map (fun v => dotsInit.getD v 0))
      let eCnt : ℕ := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
      let outIdxs := (List.range outRoots.length).filter (fun idx =>
        Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)
      let kOut : ℕ := outIdxs.length
      if Nat.blt (2 + eCnt) (kOut + vCnt) then []
      else
        let twoG : ℕ := (2 + eCnt) - (kOut + vCnt)
        if !Nat.beq (twoG &&& 1) 0 then []
        else
          let g : ℕ := twoG >>> 1
          let totD : ℕ := dSum + g
          let wt : ℕ := 1 <<< g
          if Nat.beq kOut 0 then
            if !Nat.beq totD 1 then []
            else res.map (fun (m, c) => (m, c * wt))
          else if Nat.ble 2 totD then []
          else
            let allOnes : ℕ := khSumNatList (outIdxs.map (fun idx => 1 <<< idx))
            if Nat.beq totD 1 then
              res.map (fun (m, c) => (m + allOnes, c * wt))
            else
              outIdxs.flatMap (fun idx =>
                let subMask := allOnes - (1 <<< idx)
                res.map (fun (m, c) => (m + subMask, c * wt)))) [(0, 1)]


def khComposeBasis (M0 : KhMatching) (mask01 : ℕ) (M1 : KhMatching) (mask12 : ℕ)
    (M2 : KhMatching) : List (ℕ × ℕ) :=
  let c01 := khCyclesOfMatchings M0 M1
  let c12 := khCyclesOfMatchings M1 M2
  let c02 := khCyclesOfMatchings M0 M2
  let n01 := c01.length
  let n12 := c12.length
  let nVerts := n01 + n12
  let initParent := List.range nVerts
  let parent := M1.foldl (fun par (u, _) =>
    khUfUnion par (khCycleIdxOfPt c01 u) (n01 + khCycleIdxOfPt c12 u)) initParent
  let dotsInit :=
    (List.range n01).map (fun i => if khTestBit mask01 i then 1 else 0) ++
    (List.range n12).map (fun j => if khTestBit mask12 j then 1 else 0)
  let edges := M1.map (fun (u, _) => khCycleIdxOfPt c01 u)
  let outRoots := c02.map (fun cyc => khCycleIdxOfPt c01 (cyc.headD 0))
  khEvalSurfaceComps nVerts parent dotsInit edges outRoots


def khWalkOpenAux (matchAdj : ℕ → ℕ) (glueAdj : ℕ → Option ℕ) :
    ℕ → ℕ → List ℕ → (ℕ × List ℕ)
  | 0, cur, vis => (cur, cur :: vis)
  | fuel + 1, cur, vis =>
      let nxtM := matchAdj cur
      let vis' := cur :: nxtM :: vis
      match glueAdj nxtM with
      | none => (nxtM, vis')
      | some nxtG => khWalkOpenAux matchAdj glueAdj fuel nxtG vis'


def khWalkLoopAux (matchAdj : ℕ → ℕ) (glueAdj : ℕ → Option ℕ) :
    ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | fuel + 1, cur, acc =>
      if khNatMem cur acc then acc
      else
        let nxtM := matchAdj cur
        let acc' := cur :: nxtM :: acc
        match glueAdj nxtM with
        | none => acc'
        | some nxtG => khWalkLoopAux matchAdj glueAdj fuel nxtG acc'


def khSmoothCrossing (B : List ℕ) (M : KhMatching) (c : Crossing) (res : Bool) : KhSmoothData :=
  let kB := B.length
  let nNodes := kB + 4
  let cArcs := [c.1, c.2.1, c.2.2.1, c.2.2.2.1]
  let nodeLbl : List ℕ := B ++ cArcs
  let distinctLbls := khDedupSortedNat (sortNatList nodeLbl)
  let (glues, openPairs) := distinctLbls.foldl (fun (gs, ops) lbl =>
    let occs := (List.range nNodes).filter (fun nd => Nat.beq (nodeLbl.getD nd 0) lbl)
    match occs with
    | [n1, n2] => (gs ++ [(n1, n2)], ops)
    | [n1] => (gs, ops ++ [(lbl, n1)])
    | _ => (gs, ops)) ([], [])
  let bIdxOf (u : ℕ) : ℕ := ((List.range kB).find? (fun i => Nat.beq (B.getD i 0) u)).getD 0
  let matchAdj (nd : ℕ) : ℕ :=
    if Nat.blt nd kB then
      let u := B.getD nd 0
      bIdxOf (khPartner M u)
    else
      let j := nd - kB
      let j' :=
        if res then
          match j with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
        else
          match j with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
      kB + j'
  let glueAdj (nd : ℕ) : Option ℕ :=
    match glues.find? (fun p => Nat.beq p.1 nd || Nat.beq p.2 nd) with
    | some (n1, n2) => some (if Nat.beq n1 nd then n2 else n1)
    | none => none
  let bNew := openPairs.map Prod.fst
  let (visAfterOpen, mNewRaw) := openPairs.foldl (fun (vis, mAcc) (lbl, startNd) =>
    if khNatMem startNd vis then (vis, mAcc)
    else
      let (endNd, vis') := khWalkOpenAux matchAdj glueAdj (nNodes + 1) startNd vis
      let endLbl := (openPairs.find? (fun p => Nat.beq p.2 endNd)).map Prod.fst |>.getD lbl
      let pair := if Nat.ble lbl endLbl then (lbl, endLbl) else (endLbl, lbl)
      (vis', pair :: mAcc)) ([], [])
  let mNew := khSortPairsNat mNewRaw
  let (_, loops) := (List.range nNodes).foldl (fun (vis, lAcc) nd =>
    if khNatMem nd vis then (vis, lAcc)
    else
      let comp := sortNatList (khWalkLoopAux matchAdj glueAdj (nNodes + 1) nd [])
      (vis ++ comp, lAcc ++ [comp])) (visAfterOpen, [])
  { bNew := bNew, mNew := mNew, loops := loops, glues := glues, openPairs := openPairs }


def khHorizDeloopAllBits (B : List ℕ) (c01 cOut : List (List ℕ))
    (sm0 sm1 : KhSmoothData) (maskF : ℕ) (res0 res1 : Bool) :
    List (ℕ × ℕ × ℕ × ℕ) :=
  if res0 && !res1 then []
  else
    let kB := B.length
    let nF := c01.length
    let xCnt := if Bool.beq res0 res1 then 2 else 1
    let nL0 := sm0.loops.length
    let nL1 := sm1.loops.length
    let nVerts := nF + xCnt + nL0 + nL1
    let nodeDisk (nd : ℕ) : ℕ :=
      if Nat.blt nd kB then
        khCycleIdxOfPt c01 (B.getD nd 0)
      else
        let j := nd - kB
        if !res0 && !res1 then (if Nat.blt j 2 then nF else nF + 1)
        else if res0 && res1 then (if Nat.beq j 0 || Nat.beq j 3 then nF else nF + 1)
        else nF
    let par0 := List.range nVerts
    let par1 := sm0.glues.foldl (fun p (n1, n2) => khUfUnion p (nodeDisk n1) (nodeDisk n2)) par0
    let par2 := (List.range nL0).foldl (fun p i =>
      (sm0.loops.getD i []).foldl (fun p' nd => khUfUnion p' (nF + xCnt + i) (nodeDisk nd)) p) par1
    let par3 := (List.range nL1).foldl (fun p i =>
      (sm1.loops.getD i []).foldl (fun p' nd => khUfUnion p' (nF + xCnt + nL0 + i) (nodeDisk nd)) p) par2
    let vRoot : List ℕ := (List.range nVerts).map (fun v => khUfFindAux par3 nVerts v)
    let roots := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
    let edges := sm0.glues.map (fun (n1, _) => nodeDisk n1)
    let ndOfLbl (lbl : ℕ) : ℕ :=
      ((sm0.openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0
    let outRoots := cOut.map (fun cyc => nodeDisk (ndOfLbl (cyc.headD 0)))
    roots.foldl (fun acc r =>
      if acc.isEmpty then []
      else
        let vVerts := (List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)
        let vCnt := vVerts.length
        let baseDots := khSumNatList ((List.range nF).filterMap (fun i =>
          if Nat.beq (vRoot.getD i 0) r && khTestBit maskF i then some 1 else none))
        let eCnt := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
        let outIdxs := (List.range outRoots.length).filter (fun idx =>
          Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)
        let kOut := outIdxs.length
        if Nat.blt (2 + eCnt) (kOut + vCnt) then []
        else
          let twoG := (2 + eCnt) - (kOut + vCnt)
          if !Nat.beq (twoG &&& 1) 0 then []
          else
            let g := twoG >>> 1
            let d0 := baseDots + g
            let wt := 1 <<< g
            let caps := (List.range nL0).filter (fun i => Nat.beq (vRoot.getD (nF + xCnt + i) 0) r)
            let cups := (List.range nL1).filter (fun i => Nat.beq (vRoot.getD (nF + xCnt + nL0 + i) 0) r)
            let allCaps1 := khSumNatList (caps.map (fun i => 1 <<< i))
            let extraOpts : List (ℕ × ℕ × ℕ) :=
              [(0, allCaps1, 0)] ++
              caps.map (fun i => (1, allCaps1 - (1 <<< i), 0)) ++
              cups.map (fun j => (1, allCaps1, 1 <<< j))
            let compChoices : List (ℕ × ℕ × ℕ × ℕ) :=
              extraOpts.flatMap (fun (exD, b0M, b1M) =>
                let totD := d0 + exD
                if Nat.beq kOut 0 then
                  if Nat.beq totD 1 then [(b0M, b1M, 0, wt)] else []
                else if Nat.ble 2 totD then []
                else
                  let allOut1 := khSumNatList (outIdxs.map (fun idx => 1 <<< idx))
                  if Nat.beq totD 1 then [(b0M, b1M, allOut1, wt)]
                  else outIdxs.map (fun idx => (b0M, b1M, allOut1 - (1 <<< idx), wt)))
            if compChoices.isEmpty then []
            else
              acc.flatMap (fun (b0A, b1A, mA, wA) =>
                compChoices.map (fun (b0C, b1C, mC, wC) =>
                  (b0A + b0C, b1A + b1C, mA + mC, wA * wC)))) [(0, 0, 0, 1)]


def khAddLinCombTrie (t : KhNatTrie KhFrac) (items : KhCobLinComb) (scale : KhFrac) :
    KhNatTrie KhFrac :=
  if khFracIsZero scale then t
  else
    items.foldl (fun acc (m, v) =>
      let cur := (khTrieGet acc m).getD khFracZero
      let nv := khFracAdd cur (khFracMul scale v)
      if khFracIsZero nv then khTrieSet acc m none else khTrieSet acc m (some nv)) t


def khAddNatItemsTrie (t : KhNatTrie KhFrac) (items : List (ℕ × ℕ)) (scale : KhFrac) :
    KhNatTrie KhFrac :=
  if khFracIsZero scale then t
  else
    items.foldl (fun acc (m, v) =>
      let cur := (khTrieGet acc m).getD khFracZero
      let nv := khFracAdd cur (khFracMul scale (true, v, 1))
      if khFracIsZero nv then khTrieSet acc m none else khTrieSet acc m (some nv)) t


def khInsertDeg (d : KhTangleDeg) : List KhTangleDeg → List KhTangleDeg
  | [] => [d]
  | x :: xs => if khIntLe d.h x.h then d :: x :: xs else x :: khInsertDeg d xs


def khGetObjs (T : KhTangleComplex) (h : ℤ) : List (KhMatching × ℤ) :=
  match T.degs.find? (fun d => khIntEq d.h h) with
  | some d => d.objs
  | none => []


def khGetDiff (T : KhTangleComplex) (h : ℤ) : List ((ℕ × ℕ) × KhCobLinComb) :=
  match T.degs.find? (fun d => khIntEq d.h h) with
  | some d => d.diff
  | none => []


def khSetDeg (degs : List KhTangleDeg) (h : ℤ) (objs : List (KhMatching × ℤ))
    (diff : List ((ℕ × ℕ) × KhCobLinComb)) : List KhTangleDeg :=
  let filtered := degs.filter (fun d => !khIntEq d.h h)
  if objs.isEmpty && diff.isEmpty then filtered
  else khInsertDeg (KhTangleDeg.mk h objs diff) filtered


def khInternMatchings (o1 o2 : List (KhMatching × ℤ)) :
    (List KhMatching × List (ℕ × ℤ) × List (ℕ × ℤ)) :=
  let addM (ms : List KhMatching) (M : KhMatching) : (List KhMatching × ℕ) :=
    match (List.range ms.length).find? (fun i => khMatchingEq (ms.getD i []) M) with
    | some i => (ms, i)
    | none => (ms ++ [M], ms.length)
  let (ms1, id1Rev) := o1.foldl (fun (ms, acc) (M, q) =>
    let (ms', i) := addM ms M
    (ms', (i, q) :: acc)) ([], [])
  let (ms2, id2Rev) := o2.foldl (fun (ms, acc) (M, q) =>
    let (ms', i) := addM ms M
    (ms', (i, q) :: acc)) (ms1, [])
  (ms2, id1Rev.reverse, id2Rev.reverse)


def khEmptyTangle : KhTangleComplex :=
  { frontier := [], degs := [KhTangleDeg.mk 0 [([], 0)] []] }


def khMakeScanPlanGo : List Crossing → ℕ → ℕ → Option (ℤ × ℤ) → List (Crossing × Option (ℤ × ℤ))
  | [], _, _, _ => []
  | c :: rest, rPos, rNeg, win =>
      let rPos' := if c.2.2.2.2 then rPos - 1 else rPos
      let rNeg' := if c.2.2.2.2 then rNeg else rNeg - 1
      let stepWin := win.map (fun (lo, hi) => (lo - 1 - (rPos' : ℤ), hi + 1 + (rNeg' : ℤ)))
      (c, stepWin) :: khMakeScanPlanGo rest rPos' rNeg' win


def khMakeScanPlan (crs : List Crossing) (win : Option (ℤ × ℤ)) :
    List (Crossing × Option (ℤ × ℤ)) :=
  let totPos := (crs.filter (fun c => c.2.2.2.2)).length
  let totNeg := crs.length - totPos
  khMakeScanPlanGo crs totPos totNeg win


def khClosedPairBlock (B : List ℕ) (mA0 : KhMatching) (maskA : ℕ) (mA1 mFixed : KhMatching) :
    List (ℕ × ℕ × ℕ) :=
  let cBot := khCyclesOfMatchings mA0 mFixed
  let cTop := khCyclesOfMatchings mA1 mFixed
  let cA := khCyclesOfMatchings mA0 mA1
  let nA := cA.length
  let nF := mFixed.length
  let nBot := cBot.length
  let nTop := cTop.length
  let nVerts := nA + nF + nBot + nTop
  let fixIdxOf (b : ℕ) : ℕ :=
    nA + (((List.range nF).find? (fun i =>
      let p := mFixed.getD i (0, 0)
      Nat.beq p.1 b || Nat.beq p.2 b)).getD 0)
  let par0 := List.range nVerts
  let par1 := B.foldl (fun p b => khUfUnion p (khCycleIdxOfPt cA b) (fixIdxOf b)) par0
  let par2 := (List.range nBot).foldl (fun p i =>
    (cBot.getD i []).foldl (fun p' b => khUfUnion p' (nA + nF + i) (khCycleIdxOfPt cA b)) p) par1
  let par3 := (List.range nTop).foldl (fun p j =>
    (cTop.getD j []).foldl (fun p' b => khUfUnion p' (nA + nF + nBot + j) (khCycleIdxOfPt cA b)) p) par2
  let vRoot : List ℕ := (List.range nVerts).map (fun v => khUfFindAux par3 nVerts v)
  let roots := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
  let edgeRoots := B.map (fun b => vRoot.getD (khCycleIdxOfPt cA b) 0)
  roots.foldl (fun entries r =>
    if entries.isEmpty then []
    else
      let vCnt := ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length
      let eCnt := (edgeRoots.filter (Nat.beq r)).length
      if Nat.blt (2 + eCnt) vCnt then []
      else
        let twoG := (2 + eCnt) - vCnt
        if !Nat.beq (twoG &&& 1) 0 then []
        else
          let g := twoG >>> 1
          let aDots := khSumNatList ((List.range nA).filterMap (fun i =>
            if Nat.beq (vRoot.getD i 0) r && khTestBit maskA i then some 1 else none))
          let baseD := aDots + g
          if Nat.ble 2 baseD then []
          else
            let wt := 1 <<< g
            let caps := (List.range nBot).filter (fun i => Nat.beq (vRoot.getD (nA + nF + i) 0) r)
            let cups := (List.range nTop).filter (fun j => Nat.beq (vRoot.getD (nA + nF + nBot + j) 0) r)
            let allCaps1 := khSumNatList (caps.map (fun i => 1 <<< i))
            let choices : List (ℕ × ℕ × ℕ) :=
              if Nat.beq baseD 1 then [(allCaps1, 0, wt)]
              else
                caps.map (fun i => (allCaps1 - (1 <<< i), 0, wt)) ++
                cups.map (fun j => (allCaps1, 1 <<< j, wt))
            if choices.isEmpty then []
            else
              entries.flatMap (fun (b0, b1, w0) =>
                choices.map (fun (c0, c1, wc) => (b0 + c0, b1 + c1, w0 * wc)))) [(0, 0, 1)]


def khEvalTrieMat (nSrc nDst : ℕ) (byTgt : KhNatTrie (List (ℕ × KhFrac)))
    (x : Fin nSrc → ℚ) : Fin nDst → ℚ :=
  fun j =>
    (((khTrieGet byTgt j.val).getD []).map (fun (i, c) =>
      if h : i < nSrc then khFracToRat c * x ⟨i, h⟩ else 0)).sum


def KhThreeTermNonzeroCoh (E : KhClosedThreeTerm) : Prop :=
  ∃ x : Fin E.n1 → ℚ,
    khEvalTrieMat E.n1 E.n2 E.dOutByTgt x = 0 ∧
    ¬ ∃ y : Fin E.n0 → ℚ, khEvalTrieMat E.n0 E.n1 E.dInByTgt y = x


def KhThreeTermExact (E : KhClosedThreeTerm) : Prop :=
  ∀ x : Fin E.n1 → ℚ,
    khEvalTrieMat E.n1 E.n2 E.dOutByTgt x = 0 →
    ∃ y : Fin E.n0 → ℚ, khEvalTrieMat E.n0 E.n1 E.dInByTgt y = x


def khBuildPairPrecomp (TL : KhTangleComplex) (hL_lo hL_hi : ℤ)
    (TR : KhTangleComplex) (qTarget hMid : ℤ) : KhPairPrecomp :=
  let B := TL.frontier
  let hLo := hMid - 1
  let hHi := hMid + 1
  let degsL := TL.degs.filter (fun d => khIntLe hL_lo d.h && khIntLe d.h hL_hi)
  let degsR := TR.degs
  let allMs : List KhMatching := (degsL ++ degsR).foldl (fun ms d =>
    d.objs.foldl (fun ms' (M, _) =>
      if ms'.any (khMatchingEq M) then ms' else ms' ++ [M]) ms) []
  let mIdxOf (M : KhMatching) : ℕ :=
    ((List.range allMs.length).find? (fun i => khMatchingEq (allMs.getD i []) M)).getD 0
  let mTrie : KhNatTrie KhMatching :=
    (List.range allMs.length).foldl (fun tr i => khTrieSet tr i (allMs[i]?)) .empty
  let getM (mid : ℕ) : KhMatching := (khTrieGet mTrie mid).getD []
  let nMs := allMs.length
  let cycLenTrie : KhNatTrie (KhNatTrie ℕ) :=
    (List.range nMs).foldl (fun tr1 i =>
      let m1 := getM i
      (List.range nMs).foldl (fun tr2 j =>
        let m2 := getM j
        khTrieSet2 tr2 i j (some (khCyclesOfMatchings m1 m2).length)) tr1) .empty
  let midLTrie : KhNatTrie (KhNatTrie ℕ) := degsL.foldl (fun tr d =>
    let aEnc := khEncodeInt d.h
    (List.range d.objs.length).foldl (fun tr' iL =>
      khTrieSet2 tr' aEnc iL (some (mIdxOf (d.objs.getD iL ([], 0)).1))) tr) .empty
  let midRTrie : KhNatTrie (KhNatTrie ℕ) := degsR.foldl (fun tr d =>
    let bEnc := khEncodeInt d.h
    (List.range d.objs.length).foldl (fun tr' iR =>
      khTrieSet2 tr' bEnc iR (some (mIdxOf (d.objs.getD iR ([], 0)).1))) tr) .empty
  let initBasis :
      (ℕ × ℕ × ℕ) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (ℕ × KhNatTrie ℕ)))) ×
      List (ℤ × ℕ × ℤ × ℕ) := ((0, 0, 0), .empty, [])
  let ((n0, n1, n2), pairTrie, activePairsRev) := degsL.foldl (fun stL dL =>
    let a := dL.h
    let aEnc := khEncodeInt a
    degsR.foldl (fun stR dR =>
      let b := dR.h
      let bEnc := khEncodeInt b
      let h := a + b
      if !khIntLe hLo h || !khIntLe h hHi then stR
      else
        let degSlot : ℕ := if khIntEq h hLo then 0 else if khIntEq h hMid then 1 else 2
        (List.range dL.objs.length).foldl (fun stIL iL =>
          let (_, qL) := dL.objs.getD iL ([], 0)
          let midL := (khTrieGet2 midLTrie aEnc iL).getD 0
          (List.range dR.objs.length).foldl (fun ((c0, c1, c2), pTr, actRev) iR =>
            let (_, qR) := dR.objs.getD iR ([], 0)
            let midR := (khTrieGet2 midRTrie bEnc iR).getD 0
            let c := (khTrieGet2 cycLenTrie midL midR).getD 0
            let twoPop : ℤ := qTarget - qL - qR + (c : ℤ)
            if !khIntNonneg twoPop || !khIntLe twoPop (2 * (c : ℤ)) || !khIntEven twoPop then
              ((c0, c1, c2), pTr, actRev)
            else
              let reqPop : ℕ := twoPop.toNat >>> 1
              let baseGid : ℕ := if Nat.beq degSlot 0 then c0 else if Nat.beq degSlot 1 then c1 else c2
              let (added, bMap) := (List.range (1 <<< c)).foldl (fun (cnt, bm) bits =>
                if Nat.beq (khPopcount bits) reqPop then
                  (cnt + 1, khTrieSet bm bits (some (baseGid + cnt)))
                else (cnt, bm)) (0, .empty)
              if Nat.beq added 0 then ((c0, c1, c2), pTr, actRev)
              else
                let newCounts :=
                  if Nat.beq degSlot 0 then (c0 + added, c1, c2)
                  else if Nat.beq degSlot 1 then (c0, c1 + added, c2)
                  else (c0, c1, c2 + added)
                (newCounts,
                 khTrieSet4 pTr aEnc iL bEnc iR (some (degSlot, bMap)),
                 if Nat.blt degSlot 2 then (a, iL, b, iR) :: actRev else actRev))
            stIL) stR) stL) initBasis
  let outLTrie : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb))) := degsL.foldl (fun tr d =>
    if khIntEq d.h hL_hi then tr
    else
      let aEnc := khEncodeInt d.h
      d.diff.foldl (fun tr' ((iL, jL), lc) =>
        let cur := (khTrieGet2 tr' aEnc iL).getD []
        khTrieSet2 tr' aEnc iL (some ((jL, lc) :: cur))) tr) .empty
  let outRTrie : KhNatTrie (KhNatTrie (List (ℕ × KhCobLinComb))) := degsR.foldl (fun tr d =>
    let bEnc := khEncodeInt d.h
    d.diff.foldl (fun tr' ((iR, jR), lc) =>
      let cur := (khTrieGet2 tr' bEnc iR).getD []
      khTrieSet2 tr' bEnc iR (some ((jR, lc) :: cur))) tr) .empty
  { frontier := B, n0 := n0, n1 := n1, n2 := n2, mTrie := mTrie,
    midLTrie := midLTrie, midRTrie := midRTrie, pairTrie := pairTrie,
    outLTrie := outLTrie, outRTrie := outRTrie, activePairs := activePairsRev.reverse }


def khPairStepActive (P : KhPairPrecomp)
    (st : KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ))))))
    (quad : ℤ × ℕ × ℤ × ℕ) :
    KhNatTrie (KhNatTrie KhFrac) × KhNatTrie (KhNatTrie KhFrac) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ))))) :=
  let (inTr, outTr, bCache) := st
  let (a, iL, b, iR) := quad
  let aEnc := khEncodeInt a
  let bEnc := khEncodeInt b
  match khTrieGet4 P.pairTrie aEnc iL bEnc iR with
  | none => st
  | some (degSlot, srcBMap) =>
      let addMatEntryByTgt (mTrie : KhNatTrie (KhNatTrie KhFrac)) (sGid tGid : ℕ) (val : KhFrac) :
          KhNatTrie (KhNatTrie KhFrac) :=
        if khFracIsZero val then mTrie
        else
          let cur := (khTrieGet2 mTrie tGid sGid).getD khFracZero
          let nv := khFracAdd cur val
          khTrieSet2 mTrie tGid sGid (if khFracIsZero nv then none else some nv)
      let getM (mid : ℕ) : KhMatching := (khTrieGet P.mTrie mid).getD []
      let midL0 := (khTrieGet2 P.midLTrie aEnc iL).getD 0
      let midR0 := (khTrieGet2 P.midRTrie bEnc iR).getD 0
      let a1Enc := khEncodeInt (a + 1)
      let edgesL := (khTrieGet2 P.outLTrie aEnc iL).getD []
      let (inTr1, outTr1, bCache1) := edgesL.foldl (fun (iT, oT, bC) (jL, lc) =>
        match khTrieGet4 P.pairTrie a1Enc jL bEnc iR with
        | none => (iT, oT, bC)
        | some (_, tgtBMap) =>
            let midL1 := (khTrieGet2 P.midLTrie a1Enc jL).getD 0
            lc.foldl (fun (iT2, oT2, bC2) (mL, coeff) =>
              let (triples, bC3) := match khTrieGet4 bC2 midL0 mL midL1 midR0 with
                | some ts => (ts, bC2)
                | none =>
                    let ts := khClosedPairBlock P.frontier (getM midL0) mL (getM midL1) (getM midR0)
                    (ts, khTrieSet4 bC2 midL0 mL midL1 midR0 (some ts))
              let updTrie := triples.foldl (fun mAcc (b0, b1, wt) =>
                match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
                | some sG, some tG => addMatEntryByTgt mAcc sG tG (khFracMul coeff (true, wt, 1))
                | _, _ => mAcc) (if Nat.beq degSlot 0 then iT2 else oT2)
              if Nat.beq degSlot 0 then (updTrie, oT2, bC3) else (iT2, updTrie, bC3))
              (iT, oT, bC)) (inTr, outTr, bCache)
      let sgn : KhFrac := if khIntEven a then khFracOne else khFracNegOne
      let b1Enc := khEncodeInt (b + 1)
      let edgesR := (khTrieGet2 P.outRTrie bEnc iR).getD []
      edgesR.foldl (fun (iT, oT, bC) (jR, lc) =>
        match khTrieGet4 P.pairTrie aEnc iL b1Enc jR with
        | none => (iT, oT, bC)
        | some (_, tgtBMap) =>
            let midR1 := (khTrieGet2 P.midRTrie b1Enc jR).getD 0
            lc.foldl (fun (iT2, oT2, bC2) (mR, coeff) =>
              let sCoeff := khFracMul sgn coeff
              let (triples, bC3) := match khTrieGet4 bC2 midR0 mR midR1 midL0 with
                | some ts => (ts, bC2)
                | none =>
                    let ts := khClosedPairBlock P.frontier (getM midR0) mR (getM midR1) (getM midL0)
                    (ts, khTrieSet4 bC2 midR0 mR midR1 midL0 (some ts))
              let updTrie := triples.foldl (fun mAcc (b0, b1, wt) =>
                match khTrieGet srcBMap b0, khTrieGet tgtBMap b1 with
                | some sG, some tG => addMatEntryByTgt mAcc sG tG (khFracMul sCoeff (true, wt, 1))
                | _, _ => mAcc) (if Nat.beq degSlot 0 then iT2 else oT2)
              if Nat.beq degSlot 0 then (updTrie, oT2, bC3) else (iT2, updTrie, bC3))
              (iT, oT, bC)) (inTr1, outTr1, bCache1)


def khClosedPairThreeTerm (TL : KhTangleComplex) (hL_lo hL_hi : ℤ)
    (TR : KhTangleComplex) (qTarget hMid : ℤ) : KhClosedThreeTerm :=
  let P := khBuildPairPrecomp TL hL_lo hL_hi TR qTarget hMid
  let (dInTrie, dOutTrie, _) := P.activePairs.foldl (khPairStepActive P) (.empty, .empty, .empty)
  let flattenByTgt (tr : KhNatTrie (KhNatTrie KhFrac)) : KhNatTrie (List (ℕ × KhFrac)) :=
    (khTrieToList tr).foldl (fun acc (t, sTr) =>
      khTrieSet acc t (some (khTrieToList sTr))) .empty
  { n0 := P.n0, n1 := P.n1, n2 := P.n2,
    dInByTgt := flattenByTgt dInTrie,
    dOutByTgt := flattenByTgt dOutTrie }


def piccirilloScanOrderL : List ℕ :=
  [4, 9, 29, 13, 28, 38, 16, 43, 46, 47, 41, 36, 1, 33, 35, 22, 25, 44,
   5, 31, 34, 37, 2, 8, 50, 11, 6, 21, 30, 42, 52, 51, 18, 14, 48, 0, 24, 19]


def piccirilloScanOrderR : List ℕ :=
  [40, 45, 3, 17, 10, 26, 39, 12, 7, 49, 32, 15, 23, 20, 27, 53, 54]


def khTrieGet5 {α : Type}
    (t : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie α)))))
    (k1 k2 k3 k4 k5 : ℕ) : Option α :=
  match khTrieGet t k1 with
  | none => none
  | some t2 => khTrieGet4 t2 k2 k3 k4 k5


def khTrieSet5 {α : Type}
    (t : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie α)))))
    (k1 k2 k3 k4 k5 : ℕ) (val : Option α) :
    KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie α)))) :=
  let sub := (khTrieGet t k1).getD .empty
  let sub' := khTrieSet4 sub k2 k3 k4 k5 val
  khTrieSet t k1 (if khTrieIsEmpty sub' then none else some sub')


def khElimLoopFast5 (mTable : KhNatTrie KhMatching)
    (idH idH1 : KhNatTrie (ℕ × ℤ)) :
    ℕ → List ℕ → KhNatTrie Bool → KhNatTrie Bool →
    KhNatTrie (KhNatTrie KhCobLinComb) → KhNatTrie (KhNatTrie KhCobLinComb) →
    KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ)))))) →
    (KhNatTrie Bool × KhNatTrie Bool × KhNatTrie (KhNatTrie KhCobLinComb))
  | 0, _, aliveS, aliveT, outF, _, _ => (aliveS, aliveT, outF)
  | fuel + 1, candS, aliveS, aliveT, outF, inT, compCache =>
      let cands := if candS.isEmpty then (khTrieToList outF).map Prod.fst else candS
      let rec pickFrom : List ℕ → Option (ℕ × ℕ × ℕ × KhFrac) → List ℕ →
          (Option (ℕ × ℕ × ℕ × KhFrac) × List ℕ)
        | [], best, rem => (best, rem)
        | s :: rest, best, rem =>
            if !((khTrieGet aliveS s).getD false) then pickFrom rest best rem
            else
              let row := khTrieToList ((khTrieGet outF s).getD .empty)
              let degS := row.length
              let (midS, qS) := (khTrieGet idH s).getD (0, 0)
              let rowBest : Option (ℕ × ℕ × ℕ × KhFrac) :=
                row.foldl (fun bAcc (t, lc) =>
                  let (midT, qT) := (khTrieGet idH1 t).getD (1, 0)
                  if Nat.beq midS midT && khIntEq qS qT then
                    match lc.find? (fun p => Nat.beq p.1 0) with
                    | some (_, phi) =>
                        let colLen := (khTrieToList ((khTrieGet inT t).getD .empty)).length
                        let cost := degS * colLen
                        match bAcc with
                        | none => some (cost, s, t, phi)
                        | some (cOld, _, _, _) =>
                            if Nat.blt cost cOld then some (cost, s, t, phi) else bAcc
                    | none => bAcc
                  else bAcc) none
              match rowBest with
              | none => pickFrom rest best rem
              | some (cost, _, t, phi) =>
                  if Nat.ble cost 1 then (some (cost, s, t, phi), rest ++ rem)
                  else
                    match best with
                    | none => pickFrom rest rowBest (s :: rem)
                    | some (cBest, _, _, _) =>
                        if Nat.blt cost cBest then pickFrom rest rowBest (s :: rem)
                        else pickFrom rest best (s :: rem)
      let (pivOpt, nextCands) := pickFrom cands none []
      match pivOpt with
      | none =>
          if candS.isEmpty then (aliveS, aliveT, outF)
          else khElimLoopFast5 mTable idH idH1 fuel [] aliveS aliveT outF inT compCache
      | some (_, s0, t0, phi) =>
          let negInvPhi := khFracNeg (khFracInv phi)
          let midPiv := ((khTrieGet idH s0).getD (0, 0)).1
          let mPiv := (khTrieGet mTable midPiv).getD []
          let rowS0 := khTrieToList ((khTrieGet outF s0).getD .empty)
          let colT0 := khTrieToList ((khTrieGet inT t0).getD .empty)
          let gammas := rowS0.filter (fun p => !Nat.beq p.1 t0)
          let deltas := colT0.filter (fun p => !Nat.beq p.1 s0)
          let aliveS' := khTrieSet aliveS s0 none
          let aliveT' := khTrieSet aliveT t0 none
          let inT1 := rowS0.foldl (fun acc (t, _) =>
            khTrieSet2 acc t s0 none) inT
          let outF1 := khTrieSet outF s0 none
          let outF2 := colT0.foldl (fun acc (s, _) =>
            khTrieSet2 acc s t0 none) outF1
          let inT2 := khTrieSet inT1 t0 none
          let (outF3, inT3, compCache', touchedS) :=
            deltas.foldl (fun (oAcc, iAcc, cCache, tS) (s, dLc) =>
              let midS := ((khTrieGet idH s).getD (0, 0)).1
              let mS := (khTrieGet mTable midS).getD []
              let (oAcc', iAcc', cCache') :=
                gammas.foldl (fun (oA, iA, cC) (t, gLc) =>
                  let midT := ((khTrieGet idH1 t).getD (0, 0)).1
                  let mT := (khTrieGet mTable midT).getD []
                  let (corrTrie, cC') := dLc.foldl (fun (tr1, cc1) (m01, v1) =>
                    gLc.foldl (fun (tr2, cc2) (m12, v2) =>
                      let (items, cc3) := match khTrieGet5 cc2 midS m01 midPiv midT m12 with
                        | some it => (it, cc2)
                        | none =>
                            let it := khComposeBasis mS m01 mPiv m12 mT
                            (it, khTrieSet5 cc2 midS m01 midPiv midT m12 (some it))
                      (khAddNatItemsTrie tr2 items (khFracMul v1 v2), cc3)) (tr1, cc1)) (.empty, cC)
                  let corr := khTrieToList corrTrie
                  if corr.isEmpty then (oA, iA, cC')
                  else
                    let curLc := (khTrieGet2 oA s t).getD []
                    let curTrie := khAddLinCombTrie .empty curLc khFracOne
                    let newLc := khTrieToList (khAddLinCombTrie curTrie corr negInvPhi)
                    let valOpt := if newLc.isEmpty then none else some newLc
                    (khTrieSet2 oA s t valOpt, khTrieSet2 iA t s valOpt, cC'))
                  (oAcc, iAcc, cCache)
              (oAcc', iAcc', cCache', s :: tS)) (outF2, inT2, compCache, nextCands)
          khElimLoopFast5 mTable idH idH1 fuel touchedS aliveS' aliveT' outF3 inT3 compCache'


def khGaussianEliminateDeg5 (T : KhTangleComplex) (h : ℤ) : KhTangleComplex :=
  let oH := khGetObjs T h
  let oH1 := khGetObjs T (h + 1)
  let dH := khGetDiff T h
  if oH.isEmpty || oH1.isEmpty || dH.isEmpty then T
  else
    let nS := oH.length
    let nT := oH1.length
    let (ms, idL1, idL2) := khInternMatchings oH oH1
    let mTable := (List.range ms.length).foldl (fun tr i => khTrieSet tr i (ms[i]?)) .empty
    let idH := (List.range nS).foldl (fun tr s => khTrieSet tr s (idL1[s]?)) .empty
    let idH1 := (List.range nT).foldl (fun tr t => khTrieSet tr t (idL2[t]?)) .empty
    let aliveS0 := (List.range nS).foldl (fun tr s => khTrieSet tr s (some true)) .empty
    let aliveT0 := (List.range nT).foldl (fun tr t => khTrieSet tr t (some true)) .empty
    let (out0, in0) := dH.foldl (fun (oAcc, iAcc) ((s, t), lc) =>
      if lc.isEmpty then (oAcc, iAcc)
      else (khTrieSet2 oAcc s t (some lc), khTrieSet2 iAcc t s (some lc))) (.empty, .empty)
    let (aliveS, aliveT, outFinal) :=
      khElimLoopFast5 mTable idH idH1 (2 * min nS nT + 4) (List.range nS) aliveS0 aliveT0 out0 in0 .empty
    let (sMap, newOHRev) := (List.range nS).foldl (fun (mp, lst) s =>
      if (khTrieGet aliveS s).getD false then
        match oH[s]? with
        | some obj => (khTrieSet mp s (some lst.length), obj :: lst)
        | none => (mp, lst)
      else (mp, lst)) (.empty, [])
    let newOH := newOHRev.reverse
    let (tMap, newOH1Rev) := (List.range nT).foldl (fun (mp, lst) t =>
      if (khTrieGet aliveT t).getD false then
        match oH1[t]? with
        | some obj => (khTrieSet mp t (some lst.length), obj :: lst)
        | none => (mp, lst)
      else (mp, lst)) (.empty, [])
    let newOH1 := newOH1Rev.reverse
    let newDH := (khTrieToList outFinal).flatMap (fun (s, rTrie) =>
      match khTrieGet sMap s with
      | none => []
      | some ns =>
          (khTrieToList rTrie).filterMap (fun (t, lc) =>
            match khTrieGet tMap t with
            | some nt => if lc.isEmpty then none else some ((ns, nt), lc)
            | none => none))
    let dHm1 := (khGetDiff T (h - 1)).filterMap (fun ((a, b), lc) =>
      (khTrieGet sMap b).map (fun nb => ((a, nb), lc)))
    let dHp1 := (khGetDiff T (h + 1)).filterMap (fun ((a, b), lc) =>
      (khTrieGet tMap a).map (fun na => ((na, b), lc)))
    let degs1 := khSetDeg T.degs (h - 1) (khGetObjs T (h - 1)) dHm1
    let degs2 := khSetDeg degs1 h newOH newDH
    let degs3 := khSetDeg degs2 (h + 1) newOH1 dHp1
    { T with degs := degs3 }


def khAttachAndReduceStep5 (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)) :
    KhTangleComplex :=
  let isPos := c.2.2.2.2
  let (h0, q0, h1, q1) : ℤ × ℤ × ℤ × ℤ :=
    if isPos then (0, 1, 1, 2) else (-1, -2, 0, -1)
  let bPrev := T.frontier
  let allArcs := sortNatList (bPrev ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1])
  let bNew := (khDedupSortedNat allArcs).filter (fun a =>
    Nat.beq ((allArcs.filter (Nat.beq a)).length) 1)
  let allMatchings : List KhMatching := T.degs.foldl (fun ms d =>
    d.objs.foldl (fun ms' (M, _) =>
      if ms'.any (khMatchingEq M) then ms' else ms' ++ [M]) ms) []
  let mIdxOf (M : KhMatching) : ℕ :=
    ((List.range allMatchings.length).find? (fun i => khMatchingEq (allMatchings.getD i []) M)).getD 0
  let smTable : KhNatTrie KhSmoothData :=
    (List.range allMatchings.length).foldl (fun tr i =>
      let M := allMatchings.getD i []
      let tr0 := khTrieSet tr (i <<< 1) (some (khSmoothCrossing bPrev M c false))
      khTrieSet tr0 ((i <<< 1) + 1) (some (khSmoothCrossing bPrev M c true))) .empty
  let getSm (mid : ℕ) (res : Bool) : KhSmoothData :=
    (khTrieGet smTable ((mid <<< 1) + (if res then 1 else 0))).getD
      { bNew := [], mNew := [], loops := [], glues := [], openPairs := [] }
  let initObjBuild :
      List (ℤ × (ℕ × List (KhMatching × ℤ))) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie ℕ))) ×
      KhNatTrie (KhNatTrie ℕ) := ([], .empty, .empty)
  let (newObjsRevMap, idxTrie, objMidTrie) := T.degs.foldl (fun (nMap, iTr, mTr) d =>
    let h := d.h
    let hEnc := khEncodeInt h
    (List.range d.objs.length).foldl (fun (nM, iT, mT) idx =>
      let (M, q) := d.objs.getD idx ([], 0)
      let mid := mIdxOf M
      let mT' := khTrieSet2 mT hEnc idx (some mid)
      [(false, h0, q0), (true, h1, q1)].foldl (fun (nM2, iT2, mT2) (res, dh, dq) =>
        let nh := h + dh
        let inWin := match win with
          | none => true
          | some (lo, hi) => khIntLe lo nh && khIntLe nh hi
        if !inWin then (nM2, iT2, mT2)
        else
          let sm := getSm mid res
          let lCnt := sm.loops.length
          let resKey := if res then 1 else 0
          (List.range (1 <<< lCnt)).foldl (fun (nM3, iT3, mT3) bits =>
            let pop := khPopcount bits
            let nq := q + dq + 2 * (pop : ℤ) - (lCnt : ℤ)
            let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
            let nidx := curLen
            let nM4 := (nh, (curLen + 1, (sm.mNew, nq) :: curRev)) ::
              nM3.filter (fun p => !khIntEq p.1 nh)
            let iT4 := khTrieSet4 iT3 hEnc idx resKey bits (some nidx)
            (nM4, iT4, mT3)) (nM2, iT2, mT2)) (nM, iT, mT'))
      (nMap, iTr, mTr)) initObjBuild
  let getObjMid (h : ℤ) (idx : ℕ) : ℕ :=
    (khTrieGet2 objMidTrie (khEncodeInt h) idx).getD 0
  let findNewIdx (h : ℤ) (idx : ℕ) (res : Bool) (bits : ℕ) : Option ℕ :=
    khTrieGet4 idxTrie (khEncodeInt h) idx (if res then 1 else 0) bits
  let addSingleEdge (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
      (nh : ℤ) (ns nt outMask : ℕ) (val : KhFrac) :
      List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) :=
    if khFracIsZero val then acc
    else
      let dTrie := (acc.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD .empty
      let rTrie := (khTrieGet dTrie ns).getD .empty
      let cTrie := (khTrieGet rTrie nt).getD .empty
      let cur := (khTrieGet cTrie outMask).getD khFracZero
      let nv := khFracAdd cur val
      let cTrie' := if khFracIsZero nv then khTrieSet cTrie outMask none else khTrieSet cTrie outMask (some nv)
      let rTrie' := khTrieSet rTrie nt (if khTrieIsEmpty cTrie' then none else some cTrie')
      let dTrie' := khTrieSet dTrie ns (if khTrieIsEmpty rTrie' then none else some rTrie')
      (nh, dTrie') :: acc.filter (fun p => !khIntEq p.1 nh)
  let initDiff1 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ × ℕ))))) := ([], .empty)
  let (diffAcc1, _) := T.degs.foldl (fun (acc, hdCache) (d : KhTangleDeg) =>
    let h := d.h
    d.diff.foldl (fun (acc2, hdC2) ((sIdx, tIdx), (lc : KhCobLinComb)) =>
      let mid0 := getObjMid h sIdx
      let mid1 := getObjMid (h + 1) tIdx
      let M0 := allMatchings.getD mid0 []
      let M1 := allMatchings.getD mid1 []
      [(false, h0), (true, h1)].foldl (fun (acc3, hdC3) (res, dh) =>
        let nh0 := h + dh
        let resKey := if res then 1 else 0
        let sm0 := getSm mid0 res
        let sm1 := getSm mid1 res
        lc.foldl (fun (acc4, hdC4) (mF, coeff) =>
          let (quads, hdC5) := match khTrieGet4 hdC4 mid0 mid1 resKey mF with
            | some qds => (qds, hdC4)
            | none =>
                let c01 := khCyclesOfMatchings M0 M1
                let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
                let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF res res
                (qds, khTrieSet4 hdC4 mid0 mid1 resKey mF (some qds))
          let acc5 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
            match findNewIdx h sIdx res b0, findNewIdx (h + 1) tIdx res b1 with
            | some ns, some nt =>
                addSingleEdge accQ nh0 ns nt outM (khFracMul coeff (true, wt, 1))
            | _, _ => accQ) acc4
          (acc5, hdC5)) (acc3, hdC3)) (acc2, hdC2)) (acc, hdCache)) initDiff1
  let initDiff2 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) ×
      KhNatTrie (List (ℕ × ℕ × ℕ × ℕ)) := (diffAcc1, .empty)
  let (diffAcc2, _) := T.degs.foldl (fun (acc, sadCache) (d : KhTangleDeg) =>
    let h := d.h
    let nh0 := h + h0
    let sgn : KhFrac := if khIntEven h then khFracOne else khFracNegOne
    (List.range d.objs.length).foldl (fun (acc2, sC2) idx =>
      let mid := getObjMid h idx
      let (quads, sC3) := match khTrieGet sC2 mid with
        | some qds => (qds, sC2)
        | none =>
            let M := allMatchings.getD mid []
            let sm0 := getSm mid false
            let sm1 := getSm mid true
            let c01 := khCyclesOfMatchings M M
            let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
            let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 0 false true
            (qds, khTrieSet sC2 mid (some qds))
      let acc3 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
        match findNewIdx h idx false b0, findNewIdx h idx true b1 with
        | some ns, some nt =>
            addSingleEdge accQ nh0 ns nt outM (khFracMul sgn (true, wt, 1))
        | _, _ => accQ) acc2
      (acc3, sC3)) (acc, sadCache)) initDiff2
  let collectHs : List ℤ := (newObjsRevMap.map Prod.fst ++ diffAcc2.map Prod.fst).foldl
    (fun hs z => if hs.any (khIntEq z) then hs else hs ++ [z]) []
  let sortedDegs := collectHs.foldl (fun degs nh =>
    let oList := ((newObjsRevMap.find? (fun p => khIntEq p.1 nh)).map (fun p => p.2.2.reverse)).getD []
    let dTrie := (diffAcc2.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD .empty
    let dList := (khTrieToList dTrie).flatMap (fun (ns, rTrie) =>
      (khTrieToList rTrie).filterMap (fun (nt, cTrie) =>
        let lc := khTrieToList cTrie
        if lc.isEmpty then none else some ((ns, nt), lc)))
    khSetDeg degs nh oList dList) []
  let T_unred : KhTangleComplex := { frontier := bNew, degs := sortedDegs }
  (sortedDegs.map KhTangleDeg.h).foldl khGaussianEliminateDeg5 T_unred


def khScanTangle5 (crs : List Crossing) (win : Option (ℤ × ℤ)) : KhTangleComplex :=
  (khMakeScanPlan crs win).foldl (fun T (c, w) => khAttachAndReduceStep5 T c w) khEmptyTangle


def piccirilloCrsL : PlanarDiagram :=
  piccirilloScanOrderL.map (fun r => piccirilloDiagram.getD r (0, 0, 0, 0, true))


def piccirilloCrsR : PlanarDiagram :=
  piccirilloScanOrderR.map (fun r => piccirilloDiagram.getD r (0, 0, 0, 0, true))


def piccirilloOrdCrossingSigns : List Bool :=
  (piccirilloScanOrderL ++ piccirilloScanOrderR).map (fun r => piccirilloCrossingSigns.getD r false)


def piccirilloTL5 : KhTangleComplex :=
  khScanTangle5 piccirilloCrsL (some (-11, 3))


def piccirilloTR5 : KhTangleComplex :=
  khScanTangle5 piccirilloCrsR none


def piccirilloThreeTerm5 (q hMid : ℤ) : KhClosedThreeTerm :=
  khClosedPairThreeTerm piccirilloTL5 (-12) 4 piccirilloTR5 q hMid

def IsCanonicalTrie {α : Type} : KhNatTrie α → Prop
  | .empty => True
  | .node v l r =>
      ¬(v = none ∧ l = .empty ∧ r = .empty) ∧
      (∀ vl ll rl, l = .node vl ll rl → vl = none) ∧
      IsCanonicalTrie l ∧ IsCanonicalTrie r


def IsCanonicalTrie2 {α : Type} (t : KhNatTrie (KhNatTrie α)) : Prop :=
  IsCanonicalTrie t ∧ ∀ k1 t2, khTrieGet t k1 = some t2 → IsCanonicalTrie t2 ∧ t2 ≠ .empty


def IsCanonicalTrie3 {α : Type} (t : KhNatTrie (KhNatTrie (KhNatTrie α))) : Prop :=
  IsCanonicalTrie t ∧ ∀ k1 t2, khTrieGet t k1 = some t2 → IsCanonicalTrie2 t2 ∧ t2 ≠ .empty


def IsWfFrac (a : KhFrac) : Prop := 1 ≤ a.2.2


def IsWfFracTrie (t : KhNatTrie KhFrac) : Prop :=
  IsCanonicalTrie t ∧ ∀ k v, khTrieGet t k = some v → IsWfFrac v ∧ khFracIsZero v = false


def evalCobLc (lc : KhCobLinComb) (m : ℕ) : ℚ :=
  ((lc.filter (fun p => Nat.beq p.1 m)).map (fun p => khFracToRat p.2)).sum


def TrieAndFracSpec : Prop :=
  (∀ {α : Type}, IsCanonicalTrie (.empty : KhNatTrie α)) ∧
  (∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α),
    IsCanonicalTrie t → IsCanonicalTrie (khTrieSet t k val)) ∧
  (∀ {α : Type}, IsCanonicalTrie2 (.empty : KhNatTrie (KhNatTrie α))) ∧
  (∀ {α : Type} (t : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ) (val : Option α),
    IsCanonicalTrie2 t → IsCanonicalTrie2 (khTrieSet2 t k1 k2 val)) ∧
  (∀ {α : Type} (t : KhNatTrie α) (k : ℕ) (val : Option α) (k' : ℕ),
    khTrieGet (khTrieSet t k val) k' = if k' = k then val else khTrieGet t k') ∧
  (∀ {α : Type} (t : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ) (val : Option α) (k1' k2' : ℕ),
    khTrieGet2 (khTrieSet2 t k1 k2 val) k1' k2' =
      if k1' = k1 ∧ k2' = k2 then val else khTrieGet2 t k1' k2') ∧
  (∀ {α : Type} (t : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie α))))
      (k1 k2 k3 k4 : ℕ) (val : Option α) (k1' k2' k3' k4' : ℕ),
    khTrieGet4 (khTrieSet4 t k1 k2 k3 k4 val) k1' k2' k3' k4' =
      if k1' = k1 ∧ k2' = k2 ∧ k3' = k3 ∧ k4' = k4 then val else khTrieGet4 t k1' k2' k3' k4') ∧
  (∀ {α : Type} (t : KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie α)))))
      (k1 k2 k3 k4 k5 : ℕ) (val : Option α) (k1' k2' k3' k4' k5' : ℕ),
    khTrieGet5 (khTrieSet5 t k1 k2 k3 k4 k5 val) k1' k2' k3' k4' k5' =
      if k1' = k1 ∧ k2' = k2 ∧ k3' = k3 ∧ k4' = k4 ∧ k5' = k5 then val
      else khTrieGet5 t k1' k2' k3' k4' k5') ∧
  (∀ {α : Type} (t : KhNatTrie α), khTrieIsEmpty t = true → ∀ k, khTrieGet t k = none) ∧
  (∀ {α : Type} (t : KhNatTrie α), IsCanonicalTrie t → (khTrieIsEmpty t = true ↔ t = .empty)) ∧
  (∀ {α : Type} (t : KhNatTrie α), IsCanonicalTrie t →
    ((khTrieToList t).map Prod.fst).Nodup ∧
    (∀ k x, (k, x) ∈ khTrieToList t ↔ khTrieGet t k = some x)) ∧
  Function.Injective khEncodeInt ∧
  (∀ a b : ℤ, khIntLe a b = true ↔ a ≤ b) ∧
  (∀ a b : ℤ, khIntEq a b = true ↔ a = b) ∧
  (∀ a : ℤ, khIntNonneg a = true ↔ 0 ≤ a) ∧
  (∀ a : ℤ, khIntEven a = true ↔ Even a) ∧
  (∀ m : ℕ, khPopcount m = 0 ↔ m = 0) ∧
  (∀ c bits : ℕ, bits < (1 <<< c) →
    khPopcount bits = ((List.range c).filter (khTestBit bits)).length) ∧
  IsWfFrac khFracZero ∧ IsWfFrac khFracOne ∧ IsWfFrac khFracNegOne ∧
  (∀ (b : Bool) (wt : ℕ), IsWfFrac (b, wt, 1)) ∧
  (∀ (pos : Bool) (n d : ℕ), IsWfFrac (khFracNormSigned pos n d)) ∧
  (∀ a : KhFrac, IsWfFrac a → (khFracIsZero a = true ↔ khFracToRat a = 0)) ∧
  khFracToRat khFracZero = 0 ∧ khFracToRat khFracOne = 1 ∧ khFracToRat khFracNegOne = -1 ∧
  (∀ wt : ℕ, khFracToRat (true, wt, 1) = (wt : ℚ)) ∧
  (∀ a b : KhFrac, IsWfFrac a → IsWfFrac b →
    IsWfFrac (khFracAdd a b) ∧ khFracToRat (khFracAdd a b) = khFracToRat a + khFracToRat b) ∧
  (∀ a b : KhFrac, IsWfFrac a → IsWfFrac b →
    IsWfFrac (khFracMul a b) ∧ khFracToRat (khFracMul a b) = khFracToRat a * khFracToRat b) ∧
  (∀ a : KhFrac, IsWfFrac a →
    IsWfFrac (khFracNeg a) ∧ khFracToRat (khFracNeg a) = -khFracToRat a) ∧
  (∀ a : KhFrac, IsWfFrac a → khFracIsZero a = false →
    IsWfFrac (khFracInv a) ∧ khFracToRat (khFracInv a) = (khFracToRat a)⁻¹) ∧
  (∀ t : KhNatTrie KhFrac, IsWfFracTrie t →
    ∀ m : ℕ, evalCobLc (khTrieToList t) m = khFracToRat ((khTrieGet t m).getD khFracZero)) ∧
  (∀ (t : KhNatTrie KhFrac) (items : KhCobLinComb) (scale : KhFrac),
    IsWfFracTrie t → (∀ p ∈ items, IsWfFrac p.2) → IsWfFrac scale →
    IsWfFracTrie (khAddLinCombTrie t items scale) ∧
    ∀ m : ℕ, khFracToRat ((khTrieGet (khAddLinCombTrie t items scale) m).getD khFracZero) =
      khFracToRat ((khTrieGet t m).getD khFracZero) + khFracToRat scale * evalCobLc items m) ∧
  (∀ (t : KhNatTrie KhFrac) (items : List (ℕ × ℕ)) (scale : KhFrac),
    IsWfFracTrie t → IsWfFrac scale →
    IsWfFracTrie (khAddNatItemsTrie t items scale) ∧
    ∀ m : ℕ, khFracToRat ((khTrieGet (khAddNatItemsTrie t items scale) m).getD khFracZero) =
      khFracToRat ((khTrieGet t m).getD khFracZero) +
        khFracToRat scale * (((items.filter (fun p => Nat.beq p.1 m)).map (fun p => (p.2 : ℚ))).sum))


def UfForestSpec : Prop :=
  ∀ (n : ℕ) (pairs : List (ℕ × ℕ)),
    (∀ p ∈ pairs, p.1 < n ∧ p.2 < n) →
    let par := pairs.foldl (fun p e => khUfUnion p e.1 e.2) (List.range n)
    ∀ x < n,
      khUfFindAux par n x < n ∧
      khUfFindAux par n (khUfFindAux par n x) = khUfFindAux par n x ∧
      ∀ y < n,
        (khUfFindAux par n x = khUfFindAux par n y ↔
          Relation.EqvGen (fun a b => (a, b) ∈ pairs) x y)


def IsSubCheckerboard (crs : PlanarDiagram) (cs : List Bool) : Prop :=
  cs.length = crs.length ∧
  (khColoredPortArcs crs cs true).Nodup ∧
  (khColoredPortArcs crs cs false).Nodup


def subFrontier (crs : PlanarDiagram) : List ℕ :=
  (khDedupSortedNat (sortNatList (diagramAllArcsFlat crs))).filter (fun a =>
    Nat.beq ((diagramAllArcsFlat crs).count a) 1)


def subFrontierCol (crs : PlanarDiagram) (cs : List Bool) (a : ℕ) : Bool :=
  (khColoredPortArcs crs cs true).contains a


def IsBipartiteFrontier (B : List ℕ) (col : ℕ → Bool) : Prop :=
  List.Pairwise (· < ·) B ∧
  (B.filter col).length = (B.filter (fun x => !col x)).length


def IsBipartiteMatching (B : List ℕ) (col : ℕ → Bool) (M : KhMatching) : Prop :=
  M = khSortPairsNat M ∧
  sortNatList (M.flatMap (fun p => [p.1, p.2])) = B ∧
  ∀ p ∈ M, p.1 < p.2 ∧ col p.1 ≠ col p.2


def cobIdQ : ℕ → ℚ := fun m => if m = 0 then 1 else 0


def cobCompQ (M0 M1 M2 : KhMatching) (f g : ℕ → ℚ) (m02 : ℕ) : ℚ :=
  ((List.range (1 <<< (khCyclesOfMatchings M0 M1).length)).map (fun m01 =>
    ((List.range (1 <<< (khCyclesOfMatchings M1 M2).length)).map (fun m12 =>
      f m01 * g m12 *
        (((khComposeBasis M0 m01 M1 m12 M2).filter (fun p => Nat.beq p.1 m02)).map
          (fun p => (p.2 : ℚ))).sum)).sum)).sum


def IsDegZeroCob (B : List ℕ) (M0 M1 : KhMatching) (q0 q1 : ℤ) (f : ℕ → ℚ) : Prop :=
  ∀ m : ℕ, f m ≠ 0 →
    m < (1 <<< (khCyclesOfMatchings M0 M1).length) ∧
    2 * (khPopcount m : ℤ) =
      ((khCyclesOfMatchings M0 M1).length : ℤ) - ((B.length / 2 : ℕ) : ℤ) - (q0 - q1)


def horizAttachMap (B : List ℕ) (c : Crossing) (res : Bool)
    (M0 M1 : KhMatching) (f : ℕ → ℚ) (b0 b1 outM : ℕ) : ℚ :=
  let sm0 := khSmoothCrossing B M0 c res
  let sm1 := khSmoothCrossing B M1 c res
  let c01 := khCyclesOfMatchings M0 M1
  let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
  ((List.range (1 <<< c01.length)).map (fun mF =>
    f mF *
      (((khHorizDeloopAllBits B c01 cOut sm0 sm1 mF res res).filter (fun qd =>
        Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
        (fun qd => (qd.2.2.2 : ℚ))).sum)).sum


def horizSaddleMap (B : List ℕ) (c : Crossing)
    (M : KhMatching) (b0 b1 outM : ℕ) : ℚ :=
  let sm0 := khSmoothCrossing B M c false
  let sm1 := khSmoothCrossing B M c true
  let c01 := khCyclesOfMatchings M M
  let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
  (((khHorizDeloopAllBits B c01 cOut sm0 sm1 0 false true).filter (fun qd =>
    Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
    (fun qd => (qd.2.2.2 : ℚ))).sum


def closedPairMap (B : List ℕ) (mA0 mA1 mFixed : KhMatching) (f : ℕ → ℚ) (b0 b1 : ℕ) : ℚ :=
  ((List.range (1 <<< (khCyclesOfMatchings mA0 mA1).length)).map (fun mA =>
    f mA *
      (((khClosedPairBlock B mA0 mA mA1 mFixed).filter (fun tr =>
        Nat.beq tr.1 b0 && Nat.beq tr.2.1 b1)).map
        (fun tr => (tr.2.2 : ℚ))).sum)).sum


def BipartiteCobordismSpec : Prop :=
  (∀ M0 M1 : KhMatching, khMatchingEq M0 M1 = true ↔ M0 = M1) ∧
  (∀ (crs : PlanarDiagram) (cs : List Bool),
    IsSubCheckerboard crs cs → IsBipartiteFrontier (subFrontier crs) (subFrontierCol crs cs)) ∧
  (∀ (B : List ℕ) (col : ℕ → Bool), IsBipartiteFrontier B col →
    (∀ M0 M1 : KhMatching, IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
      khCyclesOfMatchings M0 M1 = khCyclesOfMatchings M1 M0 ∧
      (khCyclesOfMatchings M0 M1).length ≤ B.length / 2) ∧
    (∀ M : KhMatching, IsBipartiteMatching B col M →
      (khCyclesOfMatchings M M).length = B.length / 2) ∧
    (∀ (M : KhMatching) (q : ℤ), IsBipartiteMatching B col M →
      IsDegZeroCob B M M q q cobIdQ) ∧
    (∀ (M0 M1 : KhMatching) (f : ℕ → ℚ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
      (∀ m, f m ≠ 0 → m < (1 <<< (khCyclesOfMatchings M0 M1).length)) →
      cobCompQ M0 M0 M1 cobIdQ f = f ∧ cobCompQ M0 M1 M1 f cobIdQ = f) ∧
    (∀ (M0 M1 M2 : KhMatching) (m01 m12 : ℕ) (p : ℕ × ℕ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 → IsBipartiteMatching B col M2 →
      p ∈ khComposeBasis M0 m01 M1 m12 M2 →
      p.1 < (1 <<< (khCyclesOfMatchings M0 M2).length)) ∧
    (∀ (M0 M1 M2 : KhMatching) (q0 q1 q2 : ℤ) (f g : ℕ → ℚ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 → IsBipartiteMatching B col M2 →
      IsDegZeroCob B M0 M1 q0 q1 f → IsDegZeroCob B M1 M2 q1 q2 g →
      IsDegZeroCob B M0 M2 q0 q2 (cobCompQ M0 M1 M2 f g)) ∧
    (∀ (M0 M1 M2 M3 : KhMatching) (f g h : ℕ → ℚ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
      IsBipartiteMatching B col M2 → IsBipartiteMatching B col M3 →
      cobCompQ M0 M2 M3 (cobCompQ M0 M1 M2 f g) h =
        cobCompQ M0 M1 M3 f (cobCompQ M1 M2 M3 g h)) ∧
    (∀ (mA0 mA1 mFixed : KhMatching) (mA : ℕ) (tr : ℕ × ℕ × ℕ),
      IsBipartiteMatching B col mA0 → IsBipartiteMatching B col mA1 →
      IsBipartiteMatching B col mFixed →
      mA < (1 <<< (khCyclesOfMatchings mA0 mA1).length) →
      tr ∈ khClosedPairBlock B mA0 mA mA1 mFixed →
      tr.1 < (1 <<< (khCyclesOfMatchings mA0 mFixed).length) ∧
      tr.2.1 < (1 <<< (khCyclesOfMatchings mA1 mFixed).length) ∧
      2 * (khPopcount tr.2.1 : ℤ) - ((khCyclesOfMatchings mA1 mFixed).length : ℤ) =
        2 * (khPopcount tr.1 : ℤ) - ((khCyclesOfMatchings mA0 mFixed).length : ℤ) -
          (2 * (khPopcount mA : ℤ) - ((khCyclesOfMatchings mA0 mA1).length : ℤ) +
            ((B.length / 2 : ℕ) : ℤ))) ∧
    (∀ (M MFix : KhMatching) (b0 b1 : ℕ),
      IsBipartiteMatching B col M → IsBipartiteMatching B col MFix →
      b0 < (1 <<< (khCyclesOfMatchings M MFix).length) →
      b1 < (1 <<< (khCyclesOfMatchings M MFix).length) →
      closedPairMap B M M MFix cobIdQ b0 b1 = if b0 = b1 then 1 else 0) ∧
    (∀ (M0 M1 M2 MFix : KhMatching) (f g : ℕ → ℚ) (b0 b2 : ℕ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
      IsBipartiteMatching B col M2 → IsBipartiteMatching B col MFix →
      closedPairMap B M0 M2 MFix (cobCompQ M0 M1 M2 f g) b0 b2 =
        ((List.range (1 <<< (khCyclesOfMatchings M1 MFix).length)).map (fun b1 =>
          closedPairMap B M0 M1 MFix f b0 b1 * closedPairMap B M1 M2 MFix g b1 b2)).sum) ∧
    (∀ (ML0 ML1 MR0 MR1 : KhMatching) (f g : ℕ → ℚ) (b00 b11 : ℕ),
      IsBipartiteMatching B col ML0 → IsBipartiteMatching B col ML1 →
      IsBipartiteMatching B col MR0 → IsBipartiteMatching B col MR1 →
      ((List.range (1 <<< (khCyclesOfMatchings ML1 MR0).length)).map (fun b10 =>
        closedPairMap B ML0 ML1 MR0 f b00 b10 * closedPairMap B MR0 MR1 ML1 g b10 b11)).sum =
      ((List.range (1 <<< (khCyclesOfMatchings ML0 MR1).length)).map (fun b01 =>
        closedPairMap B MR0 MR1 ML0 g b00 b01 * closedPairMap B ML0 ML1 MR1 f b01 b11)).sum)) ∧
  (∀ (crs : PlanarDiagram) (cs : List Bool) (c : Crossing) (s : Bool),
    IsSubCheckerboard (crs ++ [c]) (cs ++ [s]) →
    let B := subFrontier crs
    let col := subFrontierCol crs cs
    let bNew := subFrontier (crs ++ [c])
    let col' := subFrontierCol (crs ++ [c]) (cs ++ [s])
    let allArcs := sortNatList (B ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1])
    IsSubCheckerboard crs cs ∧
    (khDedupSortedNat allArcs).filter (fun a =>
      Nat.beq ((allArcs.filter (Nat.beq a)).length) 1) = bNew ∧
    (∀ (M : KhMatching) (res : Bool), IsBipartiteMatching B col M →
      (khSmoothCrossing B M c res).bNew = bNew ∧
      IsBipartiteMatching bNew col' (khSmoothCrossing B M c res).mNew) ∧
    (∀ (M0 M1 : KhMatching) (res : Bool) (mF : ℕ) (qd : ℕ × ℕ × ℕ × ℕ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
      mF < (1 <<< (khCyclesOfMatchings M0 M1).length) →
      let sm0 := khSmoothCrossing B M0 c res
      let sm1 := khSmoothCrossing B M1 c res
      let c01 := khCyclesOfMatchings M0 M1
      let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
      qd ∈ khHorizDeloopAllBits B c01 cOut sm0 sm1 mF res res →
      qd.1 < (1 <<< sm0.loops.length) ∧
      qd.2.1 < (1 <<< sm1.loops.length) ∧
      qd.2.2.1 < (1 <<< cOut.length) ∧
      2 * (khPopcount qd.2.2.1 : ℤ) - (cOut.length : ℤ) + ((bNew.length / 2 : ℕ) : ℤ) =
        (2 * (khPopcount mF : ℤ) - (c01.length : ℤ) + ((B.length / 2 : ℕ) : ℤ)) +
          (2 * (khPopcount qd.2.1 : ℤ) - (sm1.loops.length : ℤ)) -
          (2 * (khPopcount qd.1 : ℤ) - (sm0.loops.length : ℤ))) ∧
    (∀ (M : KhMatching) (qd : ℕ × ℕ × ℕ × ℕ),
      IsBipartiteMatching B col M →
      let sm0 := khSmoothCrossing B M c false
      let sm1 := khSmoothCrossing B M c true
      let c01 := khCyclesOfMatchings M M
      let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
      qd ∈ khHorizDeloopAllBits B c01 cOut sm0 sm1 0 false true →
      qd.1 < (1 <<< sm0.loops.length) ∧
      qd.2.1 < (1 <<< sm1.loops.length) ∧
      qd.2.2.1 < (1 <<< cOut.length) ∧
      2 * (khPopcount qd.2.2.1 : ℤ) - (cOut.length : ℤ) + ((bNew.length / 2 : ℕ) : ℤ) =
        1 + (2 * (khPopcount qd.2.1 : ℤ) - (sm1.loops.length : ℤ)) -
          (2 * (khPopcount qd.1 : ℤ) - (sm0.loops.length : ℤ))) ∧
    (∀ (M : KhMatching) (res : Bool) (b0 b1 : ℕ),
      IsBipartiteMatching B col M →
      b0 < (1 <<< (khSmoothCrossing B M c res).loops.length) →
      b1 < (1 <<< (khSmoothCrossing B M c res).loops.length) →
      horizAttachMap B c res M M cobIdQ b0 b1 = if b0 = b1 then cobIdQ else fun _ => 0) ∧
    (∀ (M0 M1 M2 : KhMatching) (res : Bool) (f g : ℕ → ℚ) (b0 b2 outM : ℕ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 → IsBipartiteMatching B col M2 →
      horizAttachMap B c res M0 M2 (cobCompQ M0 M1 M2 f g) b0 b2 outM =
        ((List.range (1 <<< (khSmoothCrossing B M1 c res).loops.length)).map (fun b1 =>
          cobCompQ (khSmoothCrossing B M0 c res).mNew (khSmoothCrossing B M1 c res).mNew
            (khSmoothCrossing B M2 c res).mNew
            (horizAttachMap B c res M0 M1 f b0 b1)
            (horizAttachMap B c res M1 M2 g b1 b2) outM)).sum) ∧
    (∀ (M0 M1 : KhMatching) (f : ℕ → ℚ) (b0 b1 outM : ℕ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
      ((List.range (1 <<< (khSmoothCrossing B M1 c false).loops.length)).map (fun bMid =>
        cobCompQ (khSmoothCrossing B M0 c false).mNew (khSmoothCrossing B M1 c false).mNew
          (khSmoothCrossing B M1 c true).mNew
          (horizAttachMap B c false M0 M1 f b0 bMid)
          (horizSaddleMap B c M1 bMid b1) outM)).sum =
      ((List.range (1 <<< (khSmoothCrossing B M0 c true).loops.length)).map (fun bMid =>
        cobCompQ (khSmoothCrossing B M0 c false).mNew (khSmoothCrossing B M0 c true).mNew
          (khSmoothCrossing B M1 c true).mNew
          (horizSaddleMap B c M0 b0 bMid)
          (horizAttachMap B c true M0 M1 f bMid b1) outM)).sum))


def tangleDiffEntry (T : KhTangleComplex) (h : ℤ) (s t : ℕ) : ℕ → ℚ :=
  match (khGetDiff T h).find? (fun e => Nat.beq e.1.1 s && Nat.beq e.1.2 t) with
  | some (_, lc) => evalCobLc lc
  | none => fun _ => 0


def ValidTangleComplex (B : List ℕ) (col : ℕ → Bool) (T : KhTangleComplex) : Prop :=
  T.frontier = B ∧
  IsBipartiteFrontier B col ∧
  List.Pairwise (fun d1 d2 => d1.h < d2.h) T.degs ∧
  (∀ d ∈ T.degs, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)) ∧
  (∀ h : ℤ, ∀ obj ∈ khGetObjs T h, IsBipartiteMatching B col obj.1) ∧
  (∀ h : ℤ,
    ((khGetDiff T h).map Prod.fst).Nodup ∧
    (∀ e ∈ khGetDiff T h,
      e.1.1 < (khGetObjs T h).length ∧
      e.1.2 < (khGetObjs T (h + 1)).length ∧
      e.2 ≠ [] ∧
      (e.2.map Prod.fst).Nodup ∧
      (∀ mv ∈ e.2, IsWfFrac mv.2 ∧ khFracIsZero mv.2 = false) ∧
      IsDegZeroCob B
        ((khGetObjs T h).getD e.1.1 ([], 0)).1
        ((khGetObjs T (h + 1)).getD e.1.2 ([], 0)).1
        ((khGetObjs T h).getD e.1.1 ([], 0)).2
        ((khGetObjs T (h + 1)).getD e.1.2 ([], 0)).2
        (evalCobLc e.2)) ∧
    (∀ i < (khGetObjs T h).length, ∀ k < (khGetObjs T (h + 2)).length, ∀ m : ℕ,
      ((List.range (khGetObjs T (h + 1)).length).map (fun j =>
        cobCompQ
          ((khGetObjs T h).getD i ([], 0)).1
          ((khGetObjs T (h + 1)).getD j ([], 0)).1
          ((khGetObjs T (h + 2)).getD k ([], 0)).1
          (tangleDiffEntry T h i j)
          (tangleDiffEntry T (h + 1) j k)
          m)).sum = 0))


def TangleHomotopyEquiv (B : List ℕ) (col : ℕ → Bool) (T₁ T₂ : KhTangleComplex) : Prop :=
  ValidTangleComplex B col T₁ ∧
  ValidTangleComplex B col T₂ ∧
  ∃ (F G H K : ℤ → ℕ → ℕ → ℕ → ℚ),
    (∀ h : ℤ, ∀ i < (khGetObjs T₁ h).length, ∀ j < (khGetObjs T₂ h).length,
      IsDegZeroCob B
        ((khGetObjs T₁ h).getD i ([], 0)).1 ((khGetObjs T₂ h).getD j ([], 0)).1
        ((khGetObjs T₁ h).getD i ([], 0)).2 ((khGetObjs T₂ h).getD j ([], 0)).2
        (F h i j)) ∧
    (∀ h : ℤ, ∀ j < (khGetObjs T₂ h).length, ∀ i < (khGetObjs T₁ h).length,
      IsDegZeroCob B
        ((khGetObjs T₂ h).getD j ([], 0)).1 ((khGetObjs T₁ h).getD i ([], 0)).1
        ((khGetObjs T₂ h).getD j ([], 0)).2 ((khGetObjs T₁ h).getD i ([], 0)).2
        (G h j i)) ∧
    (∀ h : ℤ, ∀ i < (khGetObjs T₁ h).length, ∀ i' < (khGetObjs T₁ (h - 1)).length,
      IsDegZeroCob B
        ((khGetObjs T₁ h).getD i ([], 0)).1 ((khGetObjs T₁ (h - 1)).getD i' ([], 0)).1
        ((khGetObjs T₁ h).getD i ([], 0)).2 ((khGetObjs T₁ (h - 1)).getD i' ([], 0)).2
        (H h i i')) ∧
    (∀ h : ℤ, ∀ j < (khGetObjs T₂ h).length, ∀ j' < (khGetObjs T₂ (h - 1)).length,
      IsDegZeroCob B
        ((khGetObjs T₂ h).getD j ([], 0)).1 ((khGetObjs T₂ (h - 1)).getD j' ([], 0)).1
        ((khGetObjs T₂ h).getD j ([], 0)).2 ((khGetObjs T₂ (h - 1)).getD j' ([], 0)).2
        (K h j j')) ∧
    (∀ h : ℤ, ∀ i < (khGetObjs T₁ h).length, ∀ j' < (khGetObjs T₂ (h + 1)).length, ∀ m : ℕ,
      ((List.range (khGetObjs T₂ h).length).map (fun j =>
        cobCompQ ((khGetObjs T₁ h).getD i ([], 0)).1 ((khGetObjs T₂ h).getD j ([], 0)).1
          ((khGetObjs T₂ (h + 1)).getD j' ([], 0)).1 (F h i j) (tangleDiffEntry T₂ h j j') m)).sum =
      ((List.range (khGetObjs T₁ (h + 1)).length).map (fun i' =>
        cobCompQ ((khGetObjs T₁ h).getD i ([], 0)).1 ((khGetObjs T₁ (h + 1)).getD i' ([], 0)).1
          ((khGetObjs T₂ (h + 1)).getD j' ([], 0)).1 (tangleDiffEntry T₁ h i i') (F (h + 1) i' j') m)).sum) ∧
    (∀ h : ℤ, ∀ j < (khGetObjs T₂ h).length, ∀ i' < (khGetObjs T₁ (h + 1)).length, ∀ m : ℕ,
      ((List.range (khGetObjs T₁ h).length).map (fun i =>
        cobCompQ ((khGetObjs T₂ h).getD j ([], 0)).1 ((khGetObjs T₁ h).getD i ([], 0)).1
          ((khGetObjs T₁ (h + 1)).getD i' ([], 0)).1 (G h j i) (tangleDiffEntry T₁ h i i') m)).sum =
      ((List.range (khGetObjs T₂ (h + 1)).length).map (fun j' =>
        cobCompQ ((khGetObjs T₂ h).getD j ([], 0)).1 ((khGetObjs T₂ (h + 1)).getD j' ([], 0)).1
          ((khGetObjs T₁ (h + 1)).getD i' ([], 0)).1 (tangleDiffEntry T₂ h j j') (G (h + 1) j' i') m)).sum) ∧
    (∀ h : ℤ, ∀ i < (khGetObjs T₁ h).length, ∀ i' < (khGetObjs T₁ h).length, ∀ m : ℕ,
      (if i = i' then cobIdQ m else 0) -
        ((List.range (khGetObjs T₂ h).length).map (fun j =>
          cobCompQ ((khGetObjs T₁ h).getD i ([], 0)).1 ((khGetObjs T₂ h).getD j ([], 0)).1
            ((khGetObjs T₁ h).getD i' ([], 0)).1 (F h i j) (G h j i') m)).sum =
      ((List.range (khGetObjs T₁ (h - 1)).length).map (fun k =>
        cobCompQ ((khGetObjs T₁ h).getD i ([], 0)).1 ((khGetObjs T₁ (h - 1)).getD k ([], 0)).1
          ((khGetObjs T₁ h).getD i' ([], 0)).1 (H h i k) (tangleDiffEntry T₁ (h - 1) k i') m)).sum +
      ((List.range (khGetObjs T₁ (h + 1)).length).map (fun k =>
        cobCompQ ((khGetObjs T₁ h).getD i ([], 0)).1 ((khGetObjs T₁ (h + 1)).getD k ([], 0)).1
          ((khGetObjs T₁ h).getD i' ([], 0)).1 (tangleDiffEntry T₁ h i k) (H (h + 1) k i') m)).sum) ∧
    (∀ h : ℤ, ∀ j < (khGetObjs T₂ h).length, ∀ j' < (khGetObjs T₂ h).length, ∀ m : ℕ,
      (if j = j' then cobIdQ m else 0) -
        ((List.range (khGetObjs T₁ h).length).map (fun i =>
          cobCompQ ((khGetObjs T₂ h).getD j ([], 0)).1 ((khGetObjs T₁ h).getD i ([], 0)).1
            ((khGetObjs T₂ h).getD j' ([], 0)).1 (G h j i) (F h i j') m)).sum =
      ((List.range (khGetObjs T₂ (h - 1)).length).map (fun k =>
        cobCompQ ((khGetObjs T₂ h).getD j ([], 0)).1 ((khGetObjs T₂ (h - 1)).getD k ([], 0)).1
          ((khGetObjs T₂ h).getD j' ([], 0)).1 (K h j k) (tangleDiffEntry T₂ (h - 1) k j') m)).sum +
      ((List.range (khGetObjs T₂ (h + 1)).length).map (fun k =>
        cobCompQ ((khGetObjs T₂ h).getD j ([], 0)).1 ((khGetObjs T₂ (h + 1)).getD k ([], 0)).1
          ((khGetObjs T₂ h).getD j' ([], 0)).1 (tangleDiffEntry T₂ h j k) (K (h + 1) k j') m)).sum)


def khAttachUnreducedStep (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)) :
    KhTangleComplex :=
  let isPos := c.2.2.2.2
  let (h0, q0, h1, q1) : ℤ × ℤ × ℤ × ℤ :=
    if isPos then (0, 1, 1, 2) else (-1, -2, 0, -1)
  let bPrev := T.frontier
  let allArcs := sortNatList (bPrev ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1])
  let bNew := (khDedupSortedNat allArcs).filter (fun a =>
    Nat.beq ((allArcs.filter (Nat.beq a)).length) 1)
  let allMatchings : List KhMatching := T.degs.foldl (fun ms d =>
    d.objs.foldl (fun ms' (M, _) =>
      if ms'.any (khMatchingEq M) then ms' else ms' ++ [M]) ms) []
  let mIdxOf (M : KhMatching) : ℕ :=
    ((List.range allMatchings.length).find? (fun i => khMatchingEq (allMatchings.getD i []) M)).getD 0
  let smTable : KhNatTrie KhSmoothData :=
    (List.range allMatchings.length).foldl (fun tr i =>
      let M := allMatchings.getD i []
      let tr0 := khTrieSet tr (i <<< 1) (some (khSmoothCrossing bPrev M c false))
      khTrieSet tr0 ((i <<< 1) + 1) (some (khSmoothCrossing bPrev M c true))) .empty
  let getSm (mid : ℕ) (res : Bool) : KhSmoothData :=
    (khTrieGet smTable ((mid <<< 1) + (if res then 1 else 0))).getD
      { bNew := [], mNew := [], loops := [], glues := [], openPairs := [] }
  let initObjBuild :
      List (ℤ × (ℕ × List (KhMatching × ℤ))) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie ℕ))) ×
      KhNatTrie (KhNatTrie ℕ) := ([], .empty, .empty)
  let (newObjsRevMap, idxTrie, objMidTrie) := T.degs.foldl (fun (nMap, iTr, mTr) d =>
    let h := d.h
    let hEnc := khEncodeInt h
    (List.range d.objs.length).foldl (fun (nM, iT, mT) idx =>
      let (M, q) := d.objs.getD idx ([], 0)
      let mid := mIdxOf M
      let mT' := khTrieSet2 mT hEnc idx (some mid)
      [(false, h0, q0), (true, h1, q1)].foldl (fun (nM2, iT2, mT2) (res, dh, dq) =>
        let nh := h + dh
        let inWin := match win with
          | none => true
          | some (lo, hi) => khIntLe lo nh && khIntLe nh hi
        if !inWin then (nM2, iT2, mT2)
        else
          let sm := getSm mid res
          let lCnt := sm.loops.length
          let resKey := if res then 1 else 0
          (List.range (1 <<< lCnt)).foldl (fun (nM3, iT3, mT3) bits =>
            let pop := khPopcount bits
            let nq := q + dq + 2 * (pop : ℤ) - (lCnt : ℤ)
            let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
            let nidx := curLen
            let nM4 := (nh, (curLen + 1, (sm.mNew, nq) :: curRev)) ::
              nM3.filter (fun p => !khIntEq p.1 nh)
            let iT4 := khTrieSet4 iT3 hEnc idx resKey bits (some nidx)
            (nM4, iT4, mT3)) (nM2, iT2, mT2)) (nM, iT, mT'))
      (nMap, iTr, mTr)) initObjBuild
  let getObjMid (h : ℤ) (idx : ℕ) : ℕ :=
    (khTrieGet2 objMidTrie (khEncodeInt h) idx).getD 0
  let findNewIdx (h : ℤ) (idx : ℕ) (res : Bool) (bits : ℕ) : Option ℕ :=
    khTrieGet4 idxTrie (khEncodeInt h) idx (if res then 1 else 0) bits
  let addSingleEdge (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
      (nh : ℤ) (ns nt outMask : ℕ) (val : KhFrac) :
      List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) :=
    if khFracIsZero val then acc
    else
      let dTrie := (acc.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD .empty
      let rTrie := (khTrieGet dTrie ns).getD .empty
      let cTrie := (khTrieGet rTrie nt).getD .empty
      let cur := (khTrieGet cTrie outMask).getD khFracZero
      let nv := khFracAdd cur val
      let cTrie' := if khFracIsZero nv then khTrieSet cTrie outMask none else khTrieSet cTrie outMask (some nv)
      let rTrie' := khTrieSet rTrie nt (if khTrieIsEmpty cTrie' then none else some cTrie')
      let dTrie' := khTrieSet dTrie ns (if khTrieIsEmpty rTrie' then none else some rTrie')
      (nh, dTrie') :: acc.filter (fun p => !khIntEq p.1 nh)
  let initDiff1 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ × ℕ))))) := ([], .empty)
  let (diffAcc1, _) := T.degs.foldl (fun (acc, hdCache) (d : KhTangleDeg) =>
    let h := d.h
    d.diff.foldl (fun (acc2, hdC2) ((sIdx, tIdx), (lc : KhCobLinComb)) =>
      let mid0 := getObjMid h sIdx
      let mid1 := getObjMid (h + 1) tIdx
      let M0 := allMatchings.getD mid0 []
      let M1 := allMatchings.getD mid1 []
      [(false, h0), (true, h1)].foldl (fun (acc3, hdC3) (res, dh) =>
        let nh0 := h + dh
        let resKey := if res then 1 else 0
        let sm0 := getSm mid0 res
        let sm1 := getSm mid1 res
        lc.foldl (fun (acc4, hdC4) (mF, coeff) =>
          let (quads, hdC5) := match khTrieGet4 hdC4 mid0 mid1 resKey mF with
            | some qds => (qds, hdC4)
            | none =>
                let c01 := khCyclesOfMatchings M0 M1
                let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
                let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF res res
                (qds, khTrieSet4 hdC4 mid0 mid1 resKey mF (some qds))
          let acc5 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
            match findNewIdx h sIdx res b0, findNewIdx (h + 1) tIdx res b1 with
            | some ns, some nt =>
                addSingleEdge accQ nh0 ns nt outM (khFracMul coeff (true, wt, 1))
            | _, _ => accQ) acc4
          (acc5, hdC5)) (acc3, hdC3)) (acc2, hdC2)) (acc, hdCache)) initDiff1
  let initDiff2 : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) ×
      KhNatTrie (List (ℕ × ℕ × ℕ × ℕ)) := (diffAcc1, .empty)
  let (diffAcc2, _) := T.degs.foldl (fun (acc, sadCache) (d : KhTangleDeg) =>
    let h := d.h
    let nh0 := h + h0
    let sgn : KhFrac := if khIntEven h then khFracOne else khFracNegOne
    (List.range d.objs.length).foldl (fun (acc2, sC2) idx =>
      let mid := getObjMid h idx
      let (quads, sC3) := match khTrieGet sC2 mid with
        | some qds => (qds, sC2)
        | none =>
            let M := allMatchings.getD mid []
            let sm0 := getSm mid false
            let sm1 := getSm mid true
            let c01 := khCyclesOfMatchings M M
            let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
            let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 0 false true
            (qds, khTrieSet sC2 mid (some qds))
      let acc3 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
        match findNewIdx h idx false b0, findNewIdx h idx true b1 with
        | some ns, some nt =>
            addSingleEdge accQ nh0 ns nt outM (khFracMul sgn (true, wt, 1))
        | _, _ => accQ) acc2
      (acc3, sC3)) (acc, sadCache)) initDiff2
  let collectHs : List ℤ := (newObjsRevMap.map Prod.fst ++ diffAcc2.map Prod.fst).foldl
    (fun hs z => if hs.any (khIntEq z) then hs else hs ++ [z]) []
  let sortedDegs := collectHs.foldl (fun degs nh =>
    let oList := ((newObjsRevMap.find? (fun p => khIntEq p.1 nh)).map (fun p => p.2.2.reverse)).getD []
    let dTrie := (diffAcc2.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD .empty
    let dList := (khTrieToList dTrie).flatMap (fun (ns, rTrie) =>
      (khTrieToList rTrie).filterMap (fun (nt, cTrie) =>
        let lc := khTrieToList cTrie
        if lc.isEmpty then none else some ((ns, nt), lc)))
    khSetDeg degs nh oList dList) []
  { frontier := bNew, degs := sortedDegs }


def khScanUnreduced (crs : PlanarDiagram) : KhTangleComplex :=
  crs.foldl (fun T c => khAttachUnreducedStep T c none) khEmptyTangle

abbrev CpucPairGen : Type := ℤ × ℕ × ℤ × ℕ × ℕ


def cpucPairGenList (XL XR : KhTangleComplex) (q h : ℤ) : List CpucPairGen :=
  XL.degs.flatMap (fun dL =>
    let a := dL.h
    let b := h - a
    let objsR := khGetObjs XR b
    (List.range dL.objs.length).flatMap (fun iL =>
      let (ML, qL) := dL.objs.getD iL ([], 0)
      (List.range objsR.length).flatMap (fun iR =>
        let (MR, qR) := objsR.getD iR ([], 0)
        let c := (khCyclesOfMatchings ML MR).length
        (List.range (1 <<< c)).filterMap (fun bits =>
          if khIntEq (qL + qR + 2 * (khPopcount bits : ℤ) - (c : ℤ)) q then
            some (a, iL, b, iR, bits)
          else none))))


def IsCpucPairChain (XL XR : KhTangleComplex) (q h : ℤ) (x : CpucPairGen → ℚ) : Prop :=
  ∀ g : CpucPairGen, x g ≠ 0 → g ∈ cpucPairGenList XL XR q h


def cpucPairDiff (XL XR : KhTangleComplex) (q : ℤ) (x : CpucPairGen → ℚ) : CpucPairGen → ℚ :=
  fun g' =>
    let (a', jL, b', jR, b1) := g'
    if (cpucPairGenList XL XR q (a' + b')).contains g' then
      let B := XL.frontier
      let ML1 := ((khGetObjs XL a').getD jL ([], 0)).1
      let MR1 := ((khGetObjs XR b').getD jR ([], 0)).1
      let objsLm1 := khGetObjs XL (a' - 1)
      let sumL : ℚ := ((List.range objsLm1.length).map (fun iL =>
        let ML0 := (objsLm1.getD iL ([], 0)).1
        let c0 := (khCyclesOfMatchings ML0 MR1).length
        ((List.range (1 <<< c0)).map (fun b0 =>
          x (a' - 1, iL, b', jR, b0) *
            closedPairMap B ML0 ML1 MR1 (tangleDiffEntry XL (a' - 1) iL jL) b0 b1)).sum)).sum
      let sgn : ℚ := if khIntEven a' then 1 else -1
      let objsRm1 := khGetObjs XR (b' - 1)
      let sumR : ℚ := ((List.range objsRm1.length).map (fun iR =>
        let MR0 := (objsRm1.getD iR ([], 0)).1
        let c0 := (khCyclesOfMatchings MR0 ML1).length
        ((List.range (1 <<< c0)).map (fun b0 =>
          sgn * x (a', jL, b' - 1, iR, b0) *
            closedPairMap B MR0 MR1 ML1 (tangleDiffEntry XR (b' - 1) iR jR) b0 b1)).sum)).sum
      sumL + sumR
    else 0


def CpucPairNonzeroCoh (XL XR : KhTangleComplex) (q h : ℤ) : Prop :=
  ∃ x : CpucPairGen → ℚ,
    IsCpucPairChain XL XR q h x ∧
    cpucPairDiff XL XR q x = 0 ∧
    ¬ ∃ y : CpucPairGen → ℚ, IsCpucPairChain XL XR q (h - 1) y ∧ cpucPairDiff XL XR q y = x


def CpucPairExactAt (XL XR : KhTangleComplex) (q h : ℤ) : Prop :=
  ∀ w : CpucPairGen → ℚ,
    IsCpucPairChain XL XR q h w →
    cpucPairDiff XL XR q w = 0 →
    ∃ u : CpucPairGen → ℚ, IsCpucPairChain XL XR q (h - 1) u ∧ cpucPairDiff XL XR q u = w


def IsCpucSubLabeling (crs : PlanarDiagram) (v f : List Bool) : Prop :=
  v.length = crs.length ∧
  f.length = 4 * crs.length ∧
  (∀ p < 4 * crs.length,
    f.getD (sigmaArcFlat crs p) false = f.getD p false ∧
    f.getD (sigmaResFlat v p) false = f.getD p false) ∧
  (∀ p < 4 * crs.length, sigmaArcFlat crs p = p → f.getD p false = false)


def cpucSubPortOfArc (crs : PlanarDiagram) (a : ℕ) : ℕ :=
  ((List.range (4 * crs.length)).find? (fun p =>
    Nat.beq ((diagramAllArcsFlat crs).getD p 0) a)).getD 0


def cpucSubPartnerArc (crs : PlanarDiagram) (v : List Bool) (a : ℕ) : ℕ :=
  let pa := cpucSubPortOfArc crs a
  match (circleOfFlat crs v pa).find? (fun q =>
    !Nat.beq q pa && Nat.beq (sigmaArcFlat crs q) q) with
  | some q => (diagramAllArcsFlat crs).getD q 0
  | none => a


def cpucSubMatching (crs : PlanarDiagram) (v : List Bool) : KhMatching :=
  let B := subFrontier crs
  khSortPairsNat ((B.filter (fun a => Nat.blt a (cpucSubPartnerArc crs v a))).map
    (fun a => (a, cpucSubPartnerArc crs v a)))


def cpucIntCircleReps (crs : PlanarDiagram) (v : List Bool) : List ℕ :=
  (circleRepsFlat crs v).filter (fun p =>
    (circleOfFlat crs v p).all (fun x => !Nat.beq (sigmaArcFlat crs x) x))


def cpucSubQ (crs : PlanarDiagram) (v f : List Bool) : ℤ :=
  (((cpucIntCircleReps crs v).map (fun p => if f.getD p false then (1 : ℤ) else -1)).sum) +
  ((v.filter (fun b => b)).length : ℤ) +
  (numPosCrossings crs : ℤ) - 2 * (numNegCrossings crs : ℤ)


def cpucIsOpenOrbit (crs : PlanarDiagram) (v : List Bool) (p : ℕ) : Bool :=
  !(circleOfFlat crs v p).all (fun x => !Nat.beq (sigmaArcFlat crs x) x)


def cpucOrbitBdryArc (crs : PlanarDiagram) (v : List Bool) (p : ℕ) : ℕ :=
  (diagramAllArcsFlat crs).getD
    (((circleOfFlat crs v p).find? (fun x => Nat.beq (sigmaArcFlat crs x) x)).getD 0) 0


def cpucSubEdgeCoeff (crs : PlanarDiagram) (v f0 v' f1 : List Bool) (r m : ℕ) : ℤ :=
  let n := crs.length
  if !(r < n) || v.getD r false || !(v' == v.set r true) then 0
  else
    let negBefore := ((crs.take r).filter (fun c => !crossingIsPos c)).length
    let onesBefore := ((v.take r).filter (fun b => b)).length
    let sgn : ℤ := if (onesBefore + negBefore) % 2 == 0 then 1 else -1
    let p0 := 4 * r
    let p1 := 4 * r + 1
    let p2 := 4 * r + 2
    let M0 := cpucSubMatching crs v
    let M1 := cpucSubMatching crs v'
    let c01 := khCyclesOfMatchings M0 M1
    if !sameCircleFlat crs v p0 p2 then
      let cm := circleOfFlat crs v' p0
      let o0 := cpucIsOpenOrbit crs v p0
      let o2 := cpucIsOpenOrbit crs v p2
      if !o0 && !o2 then
        let b0 := f0.getD p0 false
        let b2 := f0.getD p2 false
        if (b0 || b2) && (f1 == setCircleLabelFlat n cm (b0 && b2) f0) && Nat.beq m 0 then sgn else 0
      else if !o0 && o2 then
        let k := khCycleIdxOfPt c01 (cpucOrbitBdryArc crs v p2)
        let reqM := if f0.getD p0 false then 0 else (1 <<< k)
        if (f1 == setCircleLabelFlat n cm false f0) && Nat.beq m reqM then sgn else 0
      else if o0 && !o2 then
        let k := khCycleIdxOfPt c01 (cpucOrbitBdryArc crs v p0)
        let reqM := if f0.getD p2 false then 0 else (1 <<< k)
        if (f1 == setCircleLabelFlat n cm false f0) && Nat.beq m reqM then sgn else 0
      else
        if (f1 == f0) && Nat.beq m 0 then sgn else 0
    else
      let c1 := circleOfFlat crs v' p0
      let c2 := circleOfFlat crs v' p1
      if !cpucIsOpenOrbit crs v p0 then
        if !Nat.beq m 0 then 0
        else if f0.getD p0 false then
          let out1 := setCircleLabelFlat n c1 true (setCircleLabelFlat n c2 false f0)
          let out2 := setCircleLabelFlat n c1 false (setCircleLabelFlat n c2 true f0)
          (if f1 == out1 then sgn else 0) + (if f1 == out2 then sgn else 0)
        else
          let out1 := setCircleLabelFlat n c1 false (setCircleLabelFlat n c2 false f0)
          if f1 == out1 then sgn else 0
      else
        let cClosed := if !cpucIsOpenOrbit crs v' p0 then c1 else c2
        let cOpen := if !cpucIsOpenOrbit crs v' p0 then c2 else c1
        let k := khCycleIdxOfPt c01 (cpucOrbitBdryArc crs v p0)
        let outF := setCircleLabelFlat n cOpen false (setCircleLabelFlat n cClosed false f0)
        let outT := setCircleLabelFlat n cOpen false (setCircleLabelFlat n cClosed true f0)
        (if (f1 == outF) && Nat.beq m 0 then sgn else 0) +
        (if (f1 == outT) && Nat.beq m (1 <<< k) then sgn else 0)


def CpucUnreducedSpec (crs : PlanarDiagram) (col : ℕ → Bool) : Prop :=
  let m := crs.length
  let B := subFrontier crs
  let U := khScanUnreduced crs
  (diagramAllArcsFlat crs).length = 4 * m ∧
  (∀ a : ℕ, (diagramAllArcsFlat crs).count a ≤ 2) ∧
  (∀ a : ℕ, a ∈ B ↔ (diagramAllArcsFlat crs).count a = 1) ∧
  (∀ p < 4 * m,
    sigmaArcFlat crs p < 4 * m ∧
    sigmaArcFlat crs (sigmaArcFlat crs p) = p ∧
    (diagramAllArcsFlat crs).getD (sigmaArcFlat crs p) 0 = (diagramAllArcsFlat crs).getD p 0 ∧
    (sigmaArcFlat crs p = p ↔ (diagramAllArcsFlat crs).getD p 0 ∈ B) ∧
    (∀ q < 4 * m, q ≠ p →
      (diagramAllArcsFlat crs).getD q 0 = (diagramAllArcsFlat crs).getD p 0 →
      sigmaArcFlat crs p = q)) ∧
  (∀ a ∈ B,
    cpucSubPortOfArc crs a < 4 * m ∧
    (diagramAllArcsFlat crs).getD (cpucSubPortOfArc crs a) 0 = a ∧
    ∀ p < 4 * m, (diagramAllArcsFlat crs).getD p 0 = a → p = cpucSubPortOfArc crs a) ∧
  (∀ v : List Bool, v.length = m →
    (∀ p < 4 * m,
      sigmaResFlat v p < 4 * m ∧
      sigmaResFlat v p ≠ p ∧
      sigmaResFlat v (sigmaResFlat v p) = p ∧
      (circleOfFlat crs v p).Nodup ∧
      p ∈ circleOfFlat crs v p ∧
      (∀ x ∈ circleOfFlat crs v p,
        x < 4 * m ∧
        sigmaArcFlat crs x ∈ circleOfFlat crs v p ∧
        sigmaResFlat v x ∈ circleOfFlat crs v p) ∧
      (∀ S : Set ℕ, p ∈ S →
        (∀ x ∈ S, x < 4 * m → sigmaArcFlat crs x ∈ S ∧ sigmaResFlat v x ∈ S) →
        ∀ x ∈ circleOfFlat crs v p, x ∈ S)) ∧
    (∀ p q : ℕ, p < 4 * m → q < 4 * m →
      sameCircleFlat crs v p q = sameCircleFlat crs v q p) ∧
    (∀ p q w : ℕ, p < 4 * m →
      sameCircleFlat crs v p q = true → sameCircleFlat crs v q w = true →
      sameCircleFlat crs v p w = true) ∧
    (circleRepsFlat crs v).Nodup ∧
    (∀ r ∈ circleRepsFlat crs v, r < 4 * m) ∧
    (∀ r₁ ∈ circleRepsFlat crs v, ∀ r₂ ∈ circleRepsFlat crs v, r₁ ≠ r₂ →
      sameCircleFlat crs v r₁ r₂ = false) ∧
    (∀ q < 4 * m, ∃ r ∈ circleRepsFlat crs v, sameCircleFlat crs v r q = true) ∧
    IsBipartiteMatching B col (cpucSubMatching crs v) ∧
    (∀ a ∈ B,
      let b := khPartner (cpucSubMatching crs v) a
      let pa := cpucSubPortOfArc crs a
      let pb := cpucSubPortOfArc crs b
      b ∈ B ∧ b ≠ a ∧ col b ≠ col a ∧
      pb ∈ circleOfFlat crs v pa ∧
      (∀ x ∈ circleOfFlat crs v pa, sigmaArcFlat crs x = x ↔ (x = pa ∨ x = pb))) ∧
    (∀ p < 4 * m, cpucIsOpenOrbit crs v p = true →
      cpucOrbitBdryArc crs v p ∈ B ∧
      cpucSubPortOfArc crs (cpucOrbitBdryArc crs v p) ∈ circleOfFlat crs v p)) ∧
  (∀ (v : List Bool) (r : ℕ), v.length = m → r < m → v.getD r false = false →
    let v' := v.set r true
    let p0 := 4 * r
    let p1 := 4 * r + 1
    let p2 := 4 * r + 2
    (∀ q < 4 * m, q ∉ circleOfFlat crs v p0 → q ∉ circleOfFlat crs v p2 →
      ∀ x : ℕ, x ∈ circleOfFlat crs v' q ↔ x ∈ circleOfFlat crs v q) ∧
    (sameCircleFlat crs v p0 p2 = false →
      ((cpucIsOpenOrbit crs v p0 && cpucIsOpenOrbit crs v p2) = false →
        cpucSubMatching crs v' = cpucSubMatching crs v ∧
        (∀ x : ℕ, x ∈ circleOfFlat crs v' p0 ↔
          x ∈ circleOfFlat crs v p0 ∨ x ∈ circleOfFlat crs v p2)) ∧
      ((cpucIsOpenOrbit crs v p0 && cpucIsOpenOrbit crs v p2) = true →
        sameCircleFlat crs v' p0 p1 = false ∧
        cpucIsOpenOrbit crs v' p0 = true ∧
        cpucIsOpenOrbit crs v' p1 = true ∧
        (∀ x : ℕ, (x ∈ circleOfFlat crs v' p0 ∨ x ∈ circleOfFlat crs v' p1) ↔
          (x ∈ circleOfFlat crs v p0 ∨ x ∈ circleOfFlat crs v p2)) ∧
        (∃ a0 a2 : ℕ,
          a0 ∈ B ∧ a2 ∈ B ∧
          cpucSubPortOfArc crs a0 ∈ circleOfFlat crs v p0 ∧
          cpucSubPortOfArc crs a2 ∈ circleOfFlat crs v p2 ∧
          cpucSubPortOfArc crs a0 ∈ circleOfFlat crs v' p0 ∧
          cpucSubPortOfArc crs a2 ∈ circleOfFlat crs v' p0 ∧
          cpucSubPortOfArc crs (khPartner (cpucSubMatching crs v) a0) ∈ circleOfFlat crs v' p1 ∧
          cpucSubPortOfArc crs (khPartner (cpucSubMatching crs v) a2) ∈ circleOfFlat crs v' p1))) ∧
    (sameCircleFlat crs v p0 p2 = true →
      cpucSubMatching crs v' = cpucSubMatching crs v ∧
      sameCircleFlat crs v' p0 p1 = false ∧
      (∀ x : ℕ, x ∈ circleOfFlat crs v p0 ↔
        x ∈ circleOfFlat crs v' p0 ∨ x ∈ circleOfFlat crs v' p1) ∧
      (cpucIsOpenOrbit crs v p0 = false →
        cpucIsOpenOrbit crs v' p0 = false ∧ cpucIsOpenOrbit crs v' p1 = false) ∧
      (cpucIsOpenOrbit crs v p0 = true →
        cpucIsOpenOrbit crs v' p0 ≠ cpucIsOpenOrbit crs v' p1))) ∧
  ValidTangleComplex B col U ∧
  ∃ (objOf : ℤ → ℕ → List Bool × List Bool) (idxOf : List Bool × List Bool → ℕ),
    (∀ (h : ℤ) (idx : ℕ), idx < (khGetObjs U h).length →
      let vf := objOf h idx
      IsCpucSubLabeling crs vf.1 vf.2 ∧
      leeHomGrading crs vf.1 = h ∧
      idxOf vf = idx ∧
      (khGetObjs U h).getD idx ([], 0) = (cpucSubMatching crs vf.1, cpucSubQ crs vf.1 vf.2)) ∧
    (∀ v f : List Bool, IsCpucSubLabeling crs v f →
      let h := leeHomGrading crs v
      idxOf (v, f) < (khGetObjs U h).length ∧
      objOf h (idxOf (v, f)) = (v, f)) ∧
    (∀ (h : ℤ) (sIdx tIdx mMask : ℕ),
      sIdx < (khGetObjs U h).length →
      tIdx < (khGetObjs U (h + 1)).length →
      let vf0 := objOf h sIdx
      let vf1 := objOf (h + 1) tIdx
      let M0 := cpucSubMatching crs vf0.1
      let M1 := cpucSubMatching crs vf1.1
      tangleDiffEntry U h sIdx tIdx mMask =
        if mMask < (1 <<< (khCyclesOfMatchings M0 M1).length) then
          (((List.range m).map (fun r =>
            cpucSubEdgeCoeff crs vf0.1 vf0.2 vf1.1 vf1.2 r mMask)).sum : ℚ)
        else 0)

def KhWfTruncComplex (T : KhTangleComplex) : Prop :=
  List.Pairwise (fun d1 d2 => d1.h < d2.h) T.degs ∧
  (∀ d ∈ T.degs, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)) ∧
  (∀ h : ℤ, ∀ e ∈ khGetDiff T h,
    e.1.1 < (khGetObjs T h).length ∧ e.1.2 < (khGetObjs T (h + 1)).length)


def KhHomotopyCatSpec : Prop :=
  (∀ cs : List Bool, IsSubCheckerboard [] cs →
    ValidTangleComplex (subFrontier []) (subFrontierCol [] cs) khEmptyTangle) ∧
  (∀ (B : List ℕ) (col : ℕ → Bool) (T : KhTangleComplex),
    ValidTangleComplex B col T → TangleHomotopyEquiv B col T T) ∧
  (∀ (B : List ℕ) (col : ℕ → Bool) (T₁ T₂ : KhTangleComplex),
    ValidTangleComplex B col T₁ → ValidTangleComplex B col T₂ →
    (∀ h : ℤ, khGetObjs T₁ h = khGetObjs T₂ h) →
    (∀ h : ℤ, ∀ i j : ℕ, tangleDiffEntry T₁ h i j = tangleDiffEntry T₂ h i j) →
    TangleHomotopyEquiv B col T₁ T₂) ∧
  (∀ (B : List ℕ) (col : ℕ → Bool) (T₁ T₂ T₃ : KhTangleComplex),
    TangleHomotopyEquiv B col T₁ T₂ →
    TangleHomotopyEquiv B col T₂ T₃ →
    TangleHomotopyEquiv B col T₁ T₃)

def polarCompZeros {I : Type} [Fintype I] [DecidableEq I]
    (S : PolarSurface I) (r : Fin S.nComps) (assign : I → Bool) : ℕ :=
  (Finset.univ.filter (fun i : I => S.compOf i = r ∧ assign i ≠ S.pol i)).card


def polarCompWeight {I : Type} [Fintype I] [DecidableEq I]
    (S : PolarSurface I) (r : Fin S.nComps) (assign : I → Bool) : ℚ :=
  if S.d r + S.g r + polarCompZeros S r assign = 1 then (2 : ℚ) ^ (S.g r) else 0


def evalPolarSurface {I : Type} [Fintype I] [DecidableEq I]
    (S : PolarSurface I) (assign : I → Bool) : ℚ :=
  ∏ r : Fin S.nComps, polarCompWeight S r assign


def polarChiPunc {I : Type} [Fintype I] [DecidableEq I]
    (S : PolarSurface I) (r : Fin S.nComps) : ℤ :=
  2 - 2 * (S.g r : ℤ) -
    ((Finset.univ.filter (fun i : I => S.compOf i = r)).card : ℤ)


def PolarIso {I : Type} [Fintype I] [DecidableEq I]
    (S₁ S₂ : PolarSurface I) : Prop :=
  S₁.pol = S₂.pol ∧
  ∃ φ : Fin S₁.nComps ≃ Fin S₂.nComps,
    (∀ i : I, φ (S₁.compOf i) = S₂.compOf i) ∧
    (∀ r : Fin S₁.nComps, S₂.d (φ r) = S₁.d r) ∧
    (∀ r : Fin S₁.nComps, polarChiPunc S₂ (φ r) = polarChiPunc S₁ r)


def polarReindex {I J : Type} (e : J ≃ I) (S : PolarSurface I) : PolarSurface J where
  nComps := S.nComps
  g := S.g
  d := S.d
  compOf := fun j => S.compOf (e j)
  pol := fun j => S.pol (e j)


def polarDisjointUnion {I₁ I₂ : Type}
    (S₁ : PolarSurface I₁) (S₂ : PolarSurface I₂) : PolarSurface (I₁ ⊕ I₂) where
  nComps := S₁.nComps + S₂.nComps
  g := Fin.addCases S₁.g S₂.g
  d := Fin.addCases S₁.d S₂.d
  compOf := Sum.elim (fun i₁ => Fin.castAdd S₂.nComps (S₁.compOf i₁))
                     (fun i₂ => Fin.natAdd S₁.nComps (S₂.compOf i₂))
  pol := Sum.elim S₁.pol S₂.pol


def maskBits {k : ℕ} (m : ℕ) (i : Fin k) : Bool :=
  khTestBit m i.val


def MatchingGenusSpec : Prop :=
  (∀ (S Cα Cβ Cβα : Type) [Fintype S] [DecidableEq S]
      [Fintype Cα] [Fintype Cβ] [Fintype Cβα]
      (α β : Equiv.Perm S) (orb : Finset S)
      (qα : orb → Cα) (qβ : orb → Cβ) (qβα : orb → Cβα),
    orb.Nonempty →
    (∀ x : S, x ∈ orb ↔ α x ∈ orb) →
    (∀ x : S, x ∈ orb ↔ β x ∈ orb) →
    (∀ x ∈ orb, ∀ y ∈ orb, Relation.EqvGen (fun u v => α u = v ∨ β u = v) x y) →
    Function.Surjective qα → (∀ x y : orb, qα x = qα y ↔ α.SameCycle x.val y.val) →
    Function.Surjective qβ → (∀ x y : orb, qβ x = qβ y ↔ β.SameCycle x.val y.val) →
    Function.Surjective qβα → (∀ x y : orb, qβα x = qβα y ↔ (β * α).SameCycle x.val y.val) →
    ∃ g : ℕ, Fintype.card Cα + Fintype.card Cβ + Fintype.card Cβα + 2 * g =
      orb.card + 2) ∧
  (∀ (B : List ℕ) (col : ℕ → Bool), IsBipartiteFrontier B col →
    List.Pairwise (· < ·) B ∧
    B.length = 2 * (B.length / 2) ∧
    (B.filter col).length = B.length / 2 ∧
    (B.filter (fun x => !col x)).length = B.length / 2 ∧
    (∀ M : KhMatching, IsBipartiteMatching B col M →
      M.Nodup ∧
      M.length = B.length / 2 ∧
      B.length = 2 * M.length ∧
      (∀ p ∈ M, p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 < p.2 ∧ col p.1 ≠ col p.2 ∧
        khPartner M p.1 = p.2 ∧ khPartner M p.2 = p.1) ∧
      (∀ x ∈ B, khPartner M x ∈ B ∧ khPartner M x ≠ x ∧
        khPartner M (khPartner M x) = x ∧
        col (khPartner M x) = !col x ∧
        ∃! i : Fin M.length, (M[i.val]'i.isLt).1 = x ∨ (M[i.val]'i.isLt).2 = x)) ∧
    (∀ M : KhMatching, IsBipartiteMatching B col M →
      (khCyclesOfMatchings M M).length = B.length / 2) ∧
    (∀ M0 M1 : KhMatching, IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
      let cycs := khCyclesOfMatchings M0 M1
      cycs = khCyclesOfMatchings M1 M0 ∧
      cycs.length ≤ B.length / 2 ∧
      (∀ i < cycs.length,
        cycs.getD i [] ≠ [] ∧
        List.Pairwise (· < ·) (cycs.getD i []) ∧
        (∀ x ∈ cycs.getD i [], x ∈ B ∧
          khPartner M0 x ∈ cycs.getD i [] ∧ khPartner M1 x ∈ cycs.getD i [])) ∧
      (∀ x ∈ B,
        khCycleIdxOfPt cycs x < cycs.length ∧
        x ∈ cycs.getD (khCycleIdxOfPt cycs x) [] ∧
        (∀ i < cycs.length, x ∈ cycs.getD i [] ↔ i = khCycleIdxOfPt cycs x)) ∧
      (∀ x ∈ B, ∀ y ∈ B,
        (khCycleIdxOfPt cycs x = khCycleIdxOfPt cycs y ↔
          Relation.EqvGen (fun u v => khPartner M0 u = v ∨ khPartner M1 u = v) x y))))


def PolarSurfaceSpec : Prop :=
  (∀ (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      (e : J ≃ I) (S : PolarSurface I),
    (∀ assign : I → Bool,
      evalPolarSurface (polarReindex e S) (fun j => assign (e j)) = evalPolarSurface S assign) ∧
    (∀ r : Fin S.nComps, polarChiPunc (polarReindex e S) r = polarChiPunc S r)) ∧
  (∀ (I : Type) [Fintype I] [DecidableEq I] (S₁ S₂ : PolarSurface I),
    PolarIso S₁ S₂ → evalPolarSurface S₁ = evalPolarSurface S₂) ∧
  (∀ (I₁ I₂ : Type) [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
      (S₁ : PolarSurface I₁) (S₂ : PolarSurface I₂),
    (∀ (a₁ : I₁ → Bool) (a₂ : I₂ → Bool),
      evalPolarSurface (polarDisjointUnion S₁ S₂) (Sum.elim a₁ a₂) =
        evalPolarSurface S₁ a₁ * evalPolarSurface S₂ a₂) ∧
    (∀ r₁ : Fin S₁.nComps,
      polarChiPunc (polarDisjointUnion S₁ S₂) (Fin.castAdd S₂.nComps r₁) = polarChiPunc S₁ r₁) ∧
    (∀ r₂ : Fin S₂.nComps,
      polarChiPunc (polarDisjointUnion S₁ S₂) (Fin.natAdd S₁.nComps r₂) = polarChiPunc S₂ r₂)) ∧
  (∀ (I : Type) [Fintype I] [DecidableEq I] (m : ℕ)
      (S : PolarSurface (I ⊕ (Fin m ⊕ Fin m))),
    (∀ k : Fin m,
      S.pol (Sum.inr (Sum.inl k)) = true ∧ S.pol (Sum.inr (Sum.inr k)) = false) →
    let R_neck (r₁ r₂ : Fin S.nComps) : Prop :=
      ∃ k : Fin m,
        S.compOf (Sum.inr (Sum.inl k)) = r₁ ∧ S.compOf (Sum.inr (Sum.inr k)) = r₂
    ∃ (S_glued : PolarSurface I) (π : Fin S.nComps → Fin S_glued.nComps),
      Function.Surjective π ∧
      S_glued.pol = (fun i => S.pol (Sum.inl i)) ∧
      (∀ i : I, S_glued.compOf i = π (S.compOf (Sum.inl i))) ∧
      (∀ r₁ r₂ : Fin S.nComps, π r₁ = π r₂ ↔ Relation.EqvGen R_neck r₁ r₂) ∧
      (∀ c : Fin S_glued.nComps,
        S_glued.d c = ∑ r ∈ Finset.univ.filter (fun r => π r = c), S.d r) ∧
      (∀ c : Fin S_glued.nComps,
        polarChiPunc S_glued c =
          ∑ r ∈ Finset.univ.filter (fun r => π r = c), polarChiPunc S r) ∧
      (∀ assign : I → Bool,
        ((List.range (1 <<< m)).map (fun bits =>
          evalPolarSurface S
            (Sum.elim assign (Sum.elim (maskBits bits) (maskBits bits))))).sum =
          evalPolarSurface S_glued assign)) ∧
  (∀ k : ℕ, ∃ e : { bits : ℕ // bits < 1 <<< k } ≃ (Fin k → Bool),
    ∀ x, e x = maskBits x.val) ∧
  (∀ k bits : ℕ, bits < 1 <<< k →
    2 * (khPopcount bits : ℤ) - (k : ℤ) =
      ∑ i : Fin k, (if maskBits bits i then (1 : ℤ) else -1)) ∧
  (∀ (I : Type) [Fintype I] [DecidableEq I] (S : PolarSurface I) (assign : I → Bool),
    (∀ r : Fin S.nComps, S.d r = 0) →
    evalPolarSurface S assign ≠ 0 →
    (∑ i ∈ Finset.univ.filter (fun i : I => S.pol i = true),
      (if assign i then (1 : ℤ) else -1)) -
    (∑ i ∈ Finset.univ.filter (fun i : I => S.pol i = false),
      (if assign i then (1 : ℤ) else -1)) =
    - ∑ r : Fin S.nComps, polarChiPunc S r)


def ComposePolarSpec : Prop :=
  ∀ (B : List ℕ) (col : ℕ → Bool), IsBipartiteFrontier B col →
    ∀ (M0 M1 M2 : KhMatching),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 → IsBipartiteMatching B col M2 →
      let c01 := khCyclesOfMatchings M0 M1
      let c12 := khCyclesOfMatchings M1 M2
      let c02 := khCyclesOfMatchings M0 M2
      (∀ (m01 m12 : ℕ) (p : ℕ × ℕ),
        p ∈ khComposeBasis M0 m01 M1 m12 M2 → p.1 < (1 <<< c02.length)) ∧
      ∃ (S : PolarSurface (Fin c01.length ⊕ (Fin c12.length ⊕ Fin c02.length)))
        (ptComp : B.toFinset → Fin S.nComps),
        Function.Surjective ptComp ∧
        S.pol = Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true)) ∧
        (∀ r : Fin S.nComps, S.d r = 0) ∧
        (∀ x y : B.toFinset,
          ptComp x = ptComp y ↔
            Relation.EqvGen
              (fun u v => khPartner M0 u = v ∨ khPartner M1 u = v ∨ khPartner M2 u = v)
              x.val y.val) ∧
        (∀ (i : Fin c01.length) (x : B.toFinset),
          x.val ∈ c01.getD i.val [] → S.compOf (Sum.inl i) = ptComp x) ∧
        (∀ (j : Fin c12.length) (x : B.toFinset),
          x.val ∈ c12.getD j.val [] → S.compOf (Sum.inr (Sum.inl j)) = ptComp x) ∧
        (∀ (k : Fin c02.length) (x : B.toFinset),
          x.val ∈ c02.getD k.val [] → S.compOf (Sum.inr (Sum.inr k)) = ptComp x) ∧
        (∀ r : Fin S.nComps,
          polarChiPunc S r =
            - ((Finset.univ.filter (fun x : B.toFinset =>
                col x.val = true ∧ ptComp x = r)).card : ℤ)) ∧
        (∀ m01 m12 m02 : ℕ, m02 < (1 <<< c02.length) →
          (((khComposeBasis M0 m01 M1 m12 M2).filter (fun p => Nat.beq p.1 m02)).map
            (fun p => (p.2 : ℚ))).sum =
            evalPolarSurface S (Sum.elim (maskBits m01) (Sum.elim (maskBits m12) (maskBits m02))))


def ClosedPairCobSpec : Prop :=
  ∀ (B : List ℕ) (col : ℕ → Bool), IsBipartiteFrontier B col →
    (∀ (M0 M1 : KhMatching) (f : ℕ → ℚ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
      (∀ m, f m ≠ 0 → m < (1 <<< (khCyclesOfMatchings M0 M1).length)) →
      cobCompQ M0 M0 M1 cobIdQ f = f ∧ cobCompQ M0 M1 M1 f cobIdQ = f) ∧
    (∀ (M0 M1 M2 : KhMatching) (m01 m12 : ℕ) (p : ℕ × ℕ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 → IsBipartiteMatching B col M2 →
      p ∈ khComposeBasis M0 m01 M1 m12 M2 →
      p.1 < (1 <<< (khCyclesOfMatchings M0 M2).length)) ∧
    (∀ (M0 M1 M2 : KhMatching) (q0 q1 q2 : ℤ) (f g : ℕ → ℚ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 → IsBipartiteMatching B col M2 →
      IsDegZeroCob B M0 M1 q0 q1 f → IsDegZeroCob B M1 M2 q1 q2 g →
      IsDegZeroCob B M0 M2 q0 q2 (cobCompQ M0 M1 M2 f g)) ∧
    (∀ (M0 M1 M2 M3 : KhMatching) (f g h : ℕ → ℚ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
      IsBipartiteMatching B col M2 → IsBipartiteMatching B col M3 →
      cobCompQ M0 M2 M3 (cobCompQ M0 M1 M2 f g) h =
        cobCompQ M0 M1 M3 f (cobCompQ M1 M2 M3 g h)) ∧
    (∀ (mA0 mA1 mFixed : KhMatching) (mA : ℕ) (tr : ℕ × ℕ × ℕ),
      IsBipartiteMatching B col mA0 → IsBipartiteMatching B col mA1 →
      IsBipartiteMatching B col mFixed →
      mA < (1 <<< (khCyclesOfMatchings mA0 mA1).length) →
      tr ∈ khClosedPairBlock B mA0 mA mA1 mFixed →
      tr.1 < (1 <<< (khCyclesOfMatchings mA0 mFixed).length) ∧
      tr.2.1 < (1 <<< (khCyclesOfMatchings mA1 mFixed).length) ∧
      2 * (khPopcount tr.2.1 : ℤ) - ((khCyclesOfMatchings mA1 mFixed).length : ℤ) =
        2 * (khPopcount tr.1 : ℤ) - ((khCyclesOfMatchings mA0 mFixed).length : ℤ) -
          (2 * (khPopcount mA : ℤ) - ((khCyclesOfMatchings mA0 mA1).length : ℤ) +
            ((B.length / 2 : ℕ) : ℤ))) ∧
    (∀ (M MFix : KhMatching) (b0 b1 : ℕ),
      IsBipartiteMatching B col M → IsBipartiteMatching B col MFix →
      b0 < (1 <<< (khCyclesOfMatchings M MFix).length) →
      b1 < (1 <<< (khCyclesOfMatchings M MFix).length) →
      closedPairMap B M M MFix cobIdQ b0 b1 = if b0 = b1 then 1 else 0) ∧
    (∀ (M0 M1 M2 MFix : KhMatching) (f g : ℕ → ℚ) (b0 b2 : ℕ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
      IsBipartiteMatching B col M2 → IsBipartiteMatching B col MFix →
      closedPairMap B M0 M2 MFix (cobCompQ M0 M1 M2 f g) b0 b2 =
        ((List.range (1 <<< (khCyclesOfMatchings M1 MFix).length)).map (fun b1 =>
          closedPairMap B M0 M1 MFix f b0 b1 * closedPairMap B M1 M2 MFix g b1 b2)).sum) ∧
    (∀ (ML0 ML1 MR0 MR1 : KhMatching) (f g : ℕ → ℚ) (b00 b11 : ℕ),
      IsBipartiteMatching B col ML0 → IsBipartiteMatching B col ML1 →
      IsBipartiteMatching B col MR0 → IsBipartiteMatching B col MR1 →
      ((List.range (1 <<< (khCyclesOfMatchings ML1 MR0).length)).map (fun b10 =>
        closedPairMap B ML0 ML1 MR0 f b00 b10 * closedPairMap B MR0 MR1 ML1 g b10 b11)).sum =
      ((List.range (1 <<< (khCyclesOfMatchings ML0 MR1).length)).map (fun b01 =>
        closedPairMap B MR0 MR1 ML0 g b00 b01 * closedPairMap B ML0 ML1 MR1 f b01 b11)).sum)


def CrossingHorizDeloopSpec : Prop :=
  ∀ (crs : PlanarDiagram) (cs : List Bool) (c : Crossing) (s : Bool),
    IsSubCheckerboard (crs ++ [c]) (cs ++ [s]) →
    let B := subFrontier crs
    let col := subFrontierCol crs cs
    let bNew := subFrontier (crs ++ [c])
    let col' := subFrontierCol (crs ++ [c]) (cs ++ [s])
    let allArcs := sortNatList (B ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1])
    IsSubCheckerboard crs cs →
    IsBipartiteFrontier B col →
    IsBipartiteFrontier bNew col' →
    (khDedupSortedNat allArcs).filter (fun a =>
      Nat.beq ((allArcs.filter (Nat.beq a)).length) 1) = bNew →
    (∀ (M : KhMatching) (res : Bool), IsBipartiteMatching B col M →
      (khSmoothCrossing B M c res).bNew = bNew ∧
      IsBipartiteMatching bNew col' (khSmoothCrossing B M c res).mNew) ∧
    (∀ (M0 M1 : KhMatching) (res : Bool) (mF : ℕ) (qd : ℕ × ℕ × ℕ × ℕ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
      mF < (1 <<< (khCyclesOfMatchings M0 M1).length) →
      let sm0 := khSmoothCrossing B M0 c res
      let sm1 := khSmoothCrossing B M1 c res
      let c01 := khCyclesOfMatchings M0 M1
      let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
      qd ∈ khHorizDeloopAllBits B c01 cOut sm0 sm1 mF res res →
      qd.1 < (1 <<< sm0.loops.length) ∧
      qd.2.1 < (1 <<< sm1.loops.length) ∧
      qd.2.2.1 < (1 <<< cOut.length) ∧
      2 * (khPopcount qd.2.2.1 : ℤ) - (cOut.length : ℤ) + ((bNew.length / 2 : ℕ) : ℤ) =
        (2 * (khPopcount mF : ℤ) - (c01.length : ℤ) + ((B.length / 2 : ℕ) : ℤ)) +
          (2 * (khPopcount qd.2.1 : ℤ) - (sm1.loops.length : ℤ)) -
          (2 * (khPopcount qd.1 : ℤ) - (sm0.loops.length : ℤ))) ∧
    (∀ (M : KhMatching) (qd : ℕ × ℕ × ℕ × ℕ),
      IsBipartiteMatching B col M →
      let sm0 := khSmoothCrossing B M c false
      let sm1 := khSmoothCrossing B M c true
      let c01 := khCyclesOfMatchings M M
      let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
      qd ∈ khHorizDeloopAllBits B c01 cOut sm0 sm1 0 false true →
      qd.1 < (1 <<< sm0.loops.length) ∧
      qd.2.1 < (1 <<< sm1.loops.length) ∧
      qd.2.2.1 < (1 <<< cOut.length) ∧
      2 * (khPopcount qd.2.2.1 : ℤ) - (cOut.length : ℤ) + ((bNew.length / 2 : ℕ) : ℤ) =
        1 + (2 * (khPopcount qd.2.1 : ℤ) - (sm1.loops.length : ℤ)) -
          (2 * (khPopcount qd.1 : ℤ) - (sm0.loops.length : ℤ))) ∧
    (∀ (M : KhMatching) (res : Bool) (b0 b1 : ℕ),
      IsBipartiteMatching B col M →
      b0 < (1 <<< (khSmoothCrossing B M c res).loops.length) →
      b1 < (1 <<< (khSmoothCrossing B M c res).loops.length) →
      horizAttachMap B c res M M cobIdQ b0 b1 = if b0 = b1 then cobIdQ else fun _ => 0) ∧
    (∀ (M0 M1 M2 : KhMatching) (res : Bool) (f g : ℕ → ℚ) (b0 b2 outM : ℕ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 → IsBipartiteMatching B col M2 →
      horizAttachMap B c res M0 M2 (cobCompQ M0 M1 M2 f g) b0 b2 outM =
        ((List.range (1 <<< (khSmoothCrossing B M1 c res).loops.length)).map (fun b1 =>
          cobCompQ (khSmoothCrossing B M0 c res).mNew (khSmoothCrossing B M1 c res).mNew
            (khSmoothCrossing B M2 c res).mNew
            (horizAttachMap B c res M0 M1 f b0 b1)
            (horizAttachMap B c res M1 M2 g b1 b2) outM)).sum) ∧
    (∀ (M0 M1 : KhMatching) (f : ℕ → ℚ) (b0 b1 outM : ℕ),
      IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
      ((List.range (1 <<< (khSmoothCrossing B M1 c false).loops.length)).map (fun bMid =>
        cobCompQ (khSmoothCrossing B M0 c false).mNew (khSmoothCrossing B M1 c false).mNew
          (khSmoothCrossing B M1 c true).mNew
          (horizAttachMap B c false M0 M1 f b0 bMid)
          (horizSaddleMap B c M1 bMid b1) outM)).sum =
      ((List.range (1 <<< (khSmoothCrossing B M0 c true).loops.length)).map (fun bMid =>
        cobCompQ (khSmoothCrossing B M0 c false).mNew (khSmoothCrossing B M0 c true).mNew
          (khSmoothCrossing B M1 c true).mNew
          (horizSaddleMap B c M0 b0 bMid)
          (horizAttachMap B c true M0 M1 f bMid b1) outM)).sum)

def cpucUstProjSubLabel (crs : PlanarDiagram) (v f' : List Bool) : List Bool :=
  (List.range (4 * crs.length)).map (fun p =>
    if cpucIsOpenOrbit crs v p then false else f'.getD p false)


def CpucUstOrbitSpec (crs : PlanarDiagram) (cs : List Bool) : Prop :=
  let m := crs.length
  let B := subFrontier crs
  let col := subFrontierCol crs cs
  (diagramAllArcsFlat crs).length = 4 * m ∧
  (∀ a : ℕ, (diagramAllArcsFlat crs).count a ≤ 2) ∧
  (∀ a : ℕ, a ∈ B ↔ (diagramAllArcsFlat crs).count a = 1) ∧
  (∀ p < 4 * m,
    sigmaArcFlat crs p < 4 * m ∧
    sigmaArcFlat crs (sigmaArcFlat crs p) = p ∧
    (diagramAllArcsFlat crs).getD (sigmaArcFlat crs p) 0 = (diagramAllArcsFlat crs).getD p 0 ∧
    (sigmaArcFlat crs p = p ↔ (diagramAllArcsFlat crs).getD p 0 ∈ B) ∧
    (∀ q < 4 * m, q ≠ p →
      (diagramAllArcsFlat crs).getD q 0 = (diagramAllArcsFlat crs).getD p 0 →
      sigmaArcFlat crs p = q)) ∧
  (∀ a ∈ B,
    cpucSubPortOfArc crs a < 4 * m ∧
    (diagramAllArcsFlat crs).getD (cpucSubPortOfArc crs a) 0 = a ∧
    ∀ p < 4 * m, (diagramAllArcsFlat crs).getD p 0 = a → p = cpucSubPortOfArc crs a) ∧
  (∀ p < 4 * m, sigmaArcFlat crs p ≠ p →
    khPortColor cs (sigmaArcFlat crs p) = !khPortColor cs p) ∧
  (∀ p < 4 * m, sigmaArcFlat crs p = p →
    col ((diagramAllArcsFlat crs).getD p 0) = khPortColor cs p) ∧
  (∀ v : List Bool, v.length = m →
    (∀ p < 4 * m,
      sigmaResFlat v p < 4 * m ∧
      sigmaResFlat v p ≠ p ∧
      sigmaResFlat v (sigmaResFlat v p) = p ∧
      (circleOfFlat crs v p).Nodup ∧
      p ∈ circleOfFlat crs v p ∧
      (∀ x ∈ circleOfFlat crs v p,
        x < 4 * m ∧
        sigmaArcFlat crs x ∈ circleOfFlat crs v p ∧
        sigmaResFlat v x ∈ circleOfFlat crs v p) ∧
      (∀ S : Set ℕ, p ∈ S →
        (∀ x ∈ S, x < 4 * m → sigmaArcFlat crs x ∈ S ∧ sigmaResFlat v x ∈ S) →
        ∀ x ∈ circleOfFlat crs v p, x ∈ S)) ∧
    (∀ p q : ℕ, p < 4 * m → q < 4 * m →
      sameCircleFlat crs v p q = sameCircleFlat crs v q p) ∧
    (∀ p q w : ℕ, p < 4 * m →
      sameCircleFlat crs v p q = true → sameCircleFlat crs v q w = true →
      sameCircleFlat crs v p w = true) ∧
    (circleRepsFlat crs v).Nodup ∧
    (∀ r ∈ circleRepsFlat crs v, r < 4 * m) ∧
    (∀ r₁ ∈ circleRepsFlat crs v, ∀ r₂ ∈ circleRepsFlat crs v, r₁ ≠ r₂ →
      sameCircleFlat crs v r₁ r₂ = false) ∧
    (∀ q < 4 * m, ∃ r ∈ circleRepsFlat crs v, sameCircleFlat crs v r q = true) ∧
    IsBipartiteMatching B col (cpucSubMatching crs v) ∧
    (∀ a ∈ B,
      let b := khPartner (cpucSubMatching crs v) a
      let pa := cpucSubPortOfArc crs a
      let pb := cpucSubPortOfArc crs b
      b ∈ B ∧ b ≠ a ∧ col b ≠ col a ∧
      pb ∈ circleOfFlat crs v pa ∧
      (∀ x ∈ circleOfFlat crs v pa, sigmaArcFlat crs x = x ↔ (x = pa ∨ x = pb))) ∧
    (∀ p < 4 * m, cpucIsOpenOrbit crs v p = true →
      cpucOrbitBdryArc crs v p ∈ B ∧
      cpucSubPortOfArc crs (cpucOrbitBdryArc crs v p) ∈ circleOfFlat crs v p))


def CpucUstSurgerySpec (crs : PlanarDiagram) : Prop :=
  let m := crs.length
  let B := subFrontier crs
  ∀ (v : List Bool) (r : ℕ), v.length = m → r < m → v.getD r false = false →
    let v' := v.set r true
    let p0 := 4 * r
    let p1 := 4 * r + 1
    let p2 := 4 * r + 2
    (∀ q < 4 * m, q ∉ circleOfFlat crs v p0 → q ∉ circleOfFlat crs v p2 →
      ∀ x : ℕ, x ∈ circleOfFlat crs v' q ↔ x ∈ circleOfFlat crs v q) ∧
    (sameCircleFlat crs v p0 p2 = false →
      ((cpucIsOpenOrbit crs v p0 && cpucIsOpenOrbit crs v p2) = false →
        cpucSubMatching crs v' = cpucSubMatching crs v ∧
        (∀ x : ℕ, x ∈ circleOfFlat crs v' p0 ↔
          x ∈ circleOfFlat crs v p0 ∨ x ∈ circleOfFlat crs v p2)) ∧
      ((cpucIsOpenOrbit crs v p0 && cpucIsOpenOrbit crs v p2) = true →
        sameCircleFlat crs v' p0 p1 = false ∧
        cpucIsOpenOrbit crs v' p0 = true ∧
        cpucIsOpenOrbit crs v' p1 = true ∧
        (∀ x : ℕ, (x ∈ circleOfFlat crs v' p0 ∨ x ∈ circleOfFlat crs v' p1) ↔
          (x ∈ circleOfFlat crs v p0 ∨ x ∈ circleOfFlat crs v p2)) ∧
        (∃ a0 a2 : ℕ,
          a0 ∈ B ∧ a2 ∈ B ∧
          cpucSubPortOfArc crs a0 ∈ circleOfFlat crs v p0 ∧
          cpucSubPortOfArc crs a2 ∈ circleOfFlat crs v p2 ∧
          cpucSubPortOfArc crs a0 ∈ circleOfFlat crs v' p0 ∧
          cpucSubPortOfArc crs a2 ∈ circleOfFlat crs v' p0 ∧
          cpucSubPortOfArc crs (khPartner (cpucSubMatching crs v) a0) ∈ circleOfFlat crs v' p1 ∧
          cpucSubPortOfArc crs (khPartner (cpucSubMatching crs v) a2) ∈ circleOfFlat crs v' p1))) ∧
    (sameCircleFlat crs v p0 p2 = true →
      cpucSubMatching crs v' = cpucSubMatching crs v ∧
      sameCircleFlat crs v' p0 p1 = false ∧
      (∀ x : ℕ, x ∈ circleOfFlat crs v p0 ↔
        x ∈ circleOfFlat crs v' p0 ∨ x ∈ circleOfFlat crs v' p1) ∧
      (cpucIsOpenOrbit crs v p0 = false →
        cpucIsOpenOrbit crs v' p0 = false ∧ cpucIsOpenOrbit crs v' p1 = false) ∧
      (cpucIsOpenOrbit crs v p0 = true →
        cpucIsOpenOrbit crs v' p0 ≠ cpucIsOpenOrbit crs v' p1))


def CpucUstAttachMatrixSpec (crs : PlanarDiagram) (cs : List Bool)
    (c : Crossing) (s : Bool) (T : KhTangleComplex) : Prop :=
  let bPrev := subFrontier crs
  let bNew := subFrontier (crs ++ [c])
  let col' := subFrontierCol (crs ++ [c]) (cs ++ [s])
  let isPos := c.2.2.2.2
  let h0 : ℤ := if isPos then 0 else -1
  let q0 : ℤ := if isPos then 1 else -2
  let h1 : ℤ := if isPos then 1 else 0
  let q1 : ℤ := if isPos then 2 else -1
  let T' := khAttachUnreducedStep T c none
  ValidTangleComplex bNew col' T' ∧
  ∃ (stepUnpack : ℤ → ℕ → Bool × ℕ × ℕ) (stepPack : ℤ → Bool → ℕ → ℕ → ℕ),
    (∀ (nh : ℤ) (nidx : ℕ), nidx < (khGetObjs T' nh).length →
      let rib := stepUnpack nh nidx
      let res := rib.1
      let idx := rib.2.1
      let bits := rib.2.2
      let h := if res then nh - h1 else nh - h0
      let dq := if res then q1 else q0
      let obj := (khGetObjs T h).getD idx ([], 0)
      let sm := khSmoothCrossing bPrev obj.1 c res
      idx < (khGetObjs T h).length ∧
      bits < (1 <<< sm.loops.length) ∧
      stepPack h res idx bits = nidx ∧
      (khGetObjs T' nh).getD nidx ([], 0) =
        (sm.mNew, obj.2 + dq + 2 * (khPopcount bits : ℤ) - (sm.loops.length : ℤ))) ∧
    (∀ (h : ℤ) (res : Bool) (idx bits : ℕ),
      idx < (khGetObjs T h).length →
      let obj := (khGetObjs T h).getD idx ([], 0)
      let sm := khSmoothCrossing bPrev obj.1 c res
      bits < (1 <<< sm.loops.length) →
      let nh := h + (if res then h1 else h0)
      stepPack h res idx bits < (khGetObjs T' nh).length ∧
      stepUnpack nh (stepPack h res idx bits) = (res, idx, bits)) ∧
    (∀ (nh : ℤ) (ns nt outM : ℕ),
      ns < (khGetObjs T' nh).length →
      nt < (khGetObjs T' (nh + 1)).length →
      let rib0 := stepUnpack nh ns
      let rib1 := stepUnpack (nh + 1) nt
      let res0 := rib0.1
      let idx0 := rib0.2.1
      let b0 := rib0.2.2
      let res1 := rib1.1
      let idx1 := rib1.2.1
      let b1 := rib1.2.2
      let hs := if res0 then nh - h1 else nh - h0
      let ht := if res1 then (nh + 1) - h1 else (nh + 1) - h0
      let M0 := ((khGetObjs T hs).getD idx0 ([], 0)).1
      let M1 := ((khGetObjs T ht).getD idx1 ([], 0)).1
      tangleDiffEntry T' nh ns nt outM =
        match res0, res1 with
        | false, false =>
            horizAttachMap bPrev c false M0 M1 (tangleDiffEntry T hs idx0 idx1) b0 b1 outM
        | true, true =>
            horizAttachMap bPrev c true M0 M1 (tangleDiffEntry T hs idx0 idx1) b0 b1 outM
        | false, true =>
            if idx0 = idx1 then
              (if khIntEven hs then (1 : ℚ) else -1) * horizSaddleMap bPrev c M0 b0 b1 outM
            else 0
        | true, false => 0)


def CpucUstHorizFrobStepSpec (crs : PlanarDiagram) (c : Crossing) : Prop :=
  let m := crs.length
  let crs' := crs ++ [c]
  let bPrev := subFrontier crs
  let isPos := c.2.2.2.2
  let h0 : ℤ := if isPos then 0 else -1
  let q0 : ℤ := if isPos then 1 else -2
  let h1 : ℤ := if isPos then 1 else 0
  let q1 : ℤ := if isPos then 2 else -1
  ∃ (extLabel : List Bool → List Bool → Bool → ℕ → List Bool)
    (projBits : List Bool → List Bool → ℕ),
    (∀ (v f_prev : List Bool) (res : Bool) (bits : ℕ),
      IsCpucSubLabeling crs v f_prev →
      let sm := khSmoothCrossing bPrev (cpucSubMatching crs v) c res
      bits < (1 <<< sm.loops.length) →
      let v' := v ++ [res]
      let f' := extLabel v f_prev res bits
      let dh := if res then h1 else h0
      let dq := if res then q1 else q0
      IsCpucSubLabeling crs' v' f' ∧
      leeHomGrading crs' v' = leeHomGrading crs v + dh ∧
      sm.mNew = cpucSubMatching crs' v' ∧
      cpucSubQ crs' v' f' =
        cpucSubQ crs v f_prev + dq + 2 * (khPopcount bits : ℤ) - (sm.loops.length : ℤ) ∧
      cpucUstProjSubLabel crs v f' = f_prev ∧
      projBits v' f' = bits) ∧
    (∀ v' f' : List Bool, IsCpucSubLabeling crs' v' f' →
      let v := v'.take m
      let res := v'.getD m false
      let f_prev := cpucUstProjSubLabel crs v f'
      let bits := projBits v' f'
      let sm := khSmoothCrossing bPrev (cpucSubMatching crs v) c res
      v' = v ++ [res] ∧
      IsCpucSubLabeling crs v f_prev ∧
      bits < (1 <<< sm.loops.length) ∧
      extLabel v f_prev res bits = f') ∧
    (∀ (v0 f0_prev v1 f1_prev : List Bool) (res : Bool) (b0 b1 outM : ℕ),
      IsCpucSubLabeling crs v0 f0_prev →
      IsCpucSubLabeling crs v1 f1_prev →
      leeHomGrading crs v1 = leeHomGrading crs v0 + 1 →
      let M0 := cpucSubMatching crs v0
      let M1 := cpucSubMatching crs v1
      let sm0 := khSmoothCrossing bPrev M0 c res
      let sm1 := khSmoothCrossing bPrev M1 c res
      b0 < (1 <<< sm0.loops.length) →
      b1 < (1 <<< sm1.loops.length) →
      outM < (1 <<< (khCyclesOfMatchings (cpucSubMatching crs' (v0 ++ [res]))
        (cpucSubMatching crs' (v1 ++ [res]))).length) →
      let f0' := extLabel v0 f0_prev res b0
      let f1' := extLabel v1 f1_prev res b1
      cpucSubEdgeCoeff crs' (v0 ++ [res]) f0' (v1 ++ [res]) f1' m outM = 0 ∧
      ∀ r < m,
        horizAttachMap bPrev c res M0 M1
          (fun mF => if mF < (1 <<< (khCyclesOfMatchings M0 M1).length) then
            (cpucSubEdgeCoeff crs v0 f0_prev v1 f1_prev r mF : ℚ) else 0)
          b0 b1 outM =
        (cpucSubEdgeCoeff crs' (v0 ++ [res]) f0' (v1 ++ [res]) f1' r outM : ℚ)) ∧
    (∀ (v0 f0_prev v1 f1_prev : List Bool) (b0 b1 outM : ℕ),
      IsCpucSubLabeling crs v0 f0_prev →
      IsCpucSubLabeling crs v1 f1_prev →
      leeHomGrading crs v1 = leeHomGrading crs v0 →
      let M0 := cpucSubMatching crs v0
      let M1 := cpucSubMatching crs v1
      let sm0 := khSmoothCrossing bPrev M0 c false
      let sm1 := khSmoothCrossing bPrev M1 c true
      b0 < (1 <<< sm0.loops.length) →
      b1 < (1 <<< sm1.loops.length) →
      outM < (1 <<< (khCyclesOfMatchings (cpucSubMatching crs' (v0 ++ [false]))
        (cpucSubMatching crs' (v1 ++ [true]))).length) →
      let f0' := extLabel v0 f0_prev false b0
      let f1' := extLabel v1 f1_prev true b1
      (∀ r < m, cpucSubEdgeCoeff crs' (v0 ++ [false]) f0' (v1 ++ [true]) f1' r outM = 0) ∧
      ((if v0 = v1 ∧ f0_prev = f1_prev then
          (if khIntEven (leeHomGrading crs v0) then (1 : ℚ) else -1) *
            horizSaddleMap bPrev c M0 b0 b1 outM
        else 0) =
        (cpucSubEdgeCoeff crs' (v0 ++ [false]) f0' (v1 ++ [true]) f1' m outM : ℚ))) ∧
    (∀ (v0 f0_prev v1 f1_prev : List Bool) (b0 b1 outM r : ℕ),
      r < m + 1 →
      cpucSubEdgeCoeff crs' (v0 ++ [true]) (extLabel v0 f0_prev true b0)
        (v1 ++ [false]) (extLabel v1 f1_prev false b1) r outM = 0)

def CupkUnreducedData (crs : PlanarDiagram) (col : ℕ → Bool)
    (objOf : ℤ → ℕ → List Bool × List Bool)
    (idxOf : List Bool × List Bool → ℕ) : Prop :=
  let m := crs.length
  let B := subFrontier crs
  let U := khScanUnreduced crs
  (diagramAllArcsFlat crs).length = 4 * m ∧
  (∀ a : ℕ, (diagramAllArcsFlat crs).count a ≤ 2) ∧
  (∀ a : ℕ, a ∈ B ↔ (diagramAllArcsFlat crs).count a = 1) ∧
  (∀ p < 4 * m,
    sigmaArcFlat crs p < 4 * m ∧
    sigmaArcFlat crs (sigmaArcFlat crs p) = p ∧
    (diagramAllArcsFlat crs).getD (sigmaArcFlat crs p) 0 = (diagramAllArcsFlat crs).getD p 0 ∧
    (sigmaArcFlat crs p = p ↔ (diagramAllArcsFlat crs).getD p 0 ∈ B) ∧
    (∀ q < 4 * m, q ≠ p →
      (diagramAllArcsFlat crs).getD q 0 = (diagramAllArcsFlat crs).getD p 0 →
      sigmaArcFlat crs p = q)) ∧
  (∀ a ∈ B,
    cpucSubPortOfArc crs a < 4 * m ∧
    (diagramAllArcsFlat crs).getD (cpucSubPortOfArc crs a) 0 = a ∧
    ∀ p < 4 * m, (diagramAllArcsFlat crs).getD p 0 = a → p = cpucSubPortOfArc crs a) ∧
  (∀ v : List Bool, v.length = m →
    (∀ p < 4 * m,
      sigmaResFlat v p < 4 * m ∧
      sigmaResFlat v p ≠ p ∧
      sigmaResFlat v (sigmaResFlat v p) = p ∧
      (circleOfFlat crs v p).Nodup ∧
      p ∈ circleOfFlat crs v p ∧
      (∀ x ∈ circleOfFlat crs v p,
        x < 4 * m ∧
        sigmaArcFlat crs x ∈ circleOfFlat crs v p ∧
        sigmaResFlat v x ∈ circleOfFlat crs v p) ∧
      (∀ S : Set ℕ, p ∈ S →
        (∀ x ∈ S, x < 4 * m → sigmaArcFlat crs x ∈ S ∧ sigmaResFlat v x ∈ S) →
        ∀ x ∈ circleOfFlat crs v p, x ∈ S)) ∧
    (∀ p q : ℕ, p < 4 * m → q < 4 * m →
      sameCircleFlat crs v p q = sameCircleFlat crs v q p) ∧
    (∀ p q w : ℕ, p < 4 * m →
      sameCircleFlat crs v p q = true → sameCircleFlat crs v q w = true →
      sameCircleFlat crs v p w = true) ∧
    (circleRepsFlat crs v).Nodup ∧
    (∀ r ∈ circleRepsFlat crs v, r < 4 * m) ∧
    (∀ r₁ ∈ circleRepsFlat crs v, ∀ r₂ ∈ circleRepsFlat crs v, r₁ ≠ r₂ →
      sameCircleFlat crs v r₁ r₂ = false) ∧
    (∀ q < 4 * m, ∃ r ∈ circleRepsFlat crs v, sameCircleFlat crs v r q = true) ∧
    IsBipartiteMatching B col (cpucSubMatching crs v) ∧
    (∀ a ∈ B,
      let b := khPartner (cpucSubMatching crs v) a
      let pa := cpucSubPortOfArc crs a
      let pb := cpucSubPortOfArc crs b
      b ∈ B ∧ b ≠ a ∧ col b ≠ col a ∧
      pb ∈ circleOfFlat crs v pa ∧
      (∀ x ∈ circleOfFlat crs v pa, sigmaArcFlat crs x = x ↔ (x = pa ∨ x = pb))) ∧
    (∀ p < 4 * m, cpucIsOpenOrbit crs v p = true →
      cpucOrbitBdryArc crs v p ∈ B ∧
      cpucSubPortOfArc crs (cpucOrbitBdryArc crs v p) ∈ circleOfFlat crs v p)) ∧
  (∀ (v : List Bool) (r : ℕ), v.length = m → r < m → v.getD r false = false →
    let v' := v.set r true
    let p0 := 4 * r
    let p1 := 4 * r + 1
    let p2 := 4 * r + 2
    (∀ q < 4 * m, q ∉ circleOfFlat crs v p0 → q ∉ circleOfFlat crs v p2 →
      ∀ x : ℕ, x ∈ circleOfFlat crs v' q ↔ x ∈ circleOfFlat crs v q) ∧
    (sameCircleFlat crs v p0 p2 = false →
      ((cpucIsOpenOrbit crs v p0 && cpucIsOpenOrbit crs v p2) = false →
        cpucSubMatching crs v' = cpucSubMatching crs v ∧
        (∀ x : ℕ, x ∈ circleOfFlat crs v' p0 ↔
          x ∈ circleOfFlat crs v p0 ∨ x ∈ circleOfFlat crs v p2)) ∧
      ((cpucIsOpenOrbit crs v p0 && cpucIsOpenOrbit crs v p2) = true →
        sameCircleFlat crs v' p0 p1 = false ∧
        cpucIsOpenOrbit crs v' p0 = true ∧
        cpucIsOpenOrbit crs v' p1 = true ∧
        (∀ x : ℕ, (x ∈ circleOfFlat crs v' p0 ∨ x ∈ circleOfFlat crs v' p1) ↔
          (x ∈ circleOfFlat crs v p0 ∨ x ∈ circleOfFlat crs v p2)) ∧
        (∃ a0 a2 : ℕ,
          a0 ∈ B ∧ a2 ∈ B ∧
          cpucSubPortOfArc crs a0 ∈ circleOfFlat crs v p0 ∧
          cpucSubPortOfArc crs a2 ∈ circleOfFlat crs v p2 ∧
          cpucSubPortOfArc crs a0 ∈ circleOfFlat crs v' p0 ∧
          cpucSubPortOfArc crs a2 ∈ circleOfFlat crs v' p0 ∧
          cpucSubPortOfArc crs (khPartner (cpucSubMatching crs v) a0) ∈ circleOfFlat crs v' p1 ∧
          cpucSubPortOfArc crs (khPartner (cpucSubMatching crs v) a2) ∈ circleOfFlat crs v' p1))) ∧
    (sameCircleFlat crs v p0 p2 = true →
      cpucSubMatching crs v' = cpucSubMatching crs v ∧
      sameCircleFlat crs v' p0 p1 = false ∧
      (∀ x : ℕ, x ∈ circleOfFlat crs v p0 ↔
        x ∈ circleOfFlat crs v' p0 ∨ x ∈ circleOfFlat crs v' p1) ∧
      (cpucIsOpenOrbit crs v p0 = false →
        cpucIsOpenOrbit crs v' p0 = false ∧ cpucIsOpenOrbit crs v' p1 = false) ∧
      (cpucIsOpenOrbit crs v p0 = true →
        cpucIsOpenOrbit crs v' p0 ≠ cpucIsOpenOrbit crs v' p1))) ∧
  ValidTangleComplex B col U ∧
  (∀ (h : ℤ) (idx : ℕ), idx < (khGetObjs U h).length →
    let vf := objOf h idx
    IsCpucSubLabeling crs vf.1 vf.2 ∧
    leeHomGrading crs vf.1 = h ∧
    idxOf vf = idx ∧
    (khGetObjs U h).getD idx ([], 0) = (cpucSubMatching crs vf.1, cpucSubQ crs vf.1 vf.2)) ∧
  (∀ v f : List Bool, IsCpucSubLabeling crs v f →
    let h := leeHomGrading crs v
    idxOf (v, f) < (khGetObjs U h).length ∧
    objOf h (idxOf (v, f)) = (v, f)) ∧
  (∀ (h : ℤ) (sIdx tIdx mMask : ℕ),
    sIdx < (khGetObjs U h).length →
    tIdx < (khGetObjs U (h + 1)).length →
    let vf0 := objOf h sIdx
    let vf1 := objOf (h + 1) tIdx
    let M0 := cpucSubMatching crs vf0.1
    let M1 := cpucSubMatching crs vf1.1
    tangleDiffEntry U h sIdx tIdx mMask =
      if mMask < (1 <<< (khCyclesOfMatchings M0 M1).length) then
        (((List.range m).map (fun r =>
          cpucSubEdgeCoeff crs vf0.1 vf0.2 vf1.1 vf1.2 r mMask)).sum : ℚ)
      else 0)


def cupkBitsOfPred : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | c + 1, P => cupkBitsOfPred c P + (if P c then 1 <<< c else 0)


def cupkGlueGen (crsL crsR : PlanarDiagram)
    (objOfL objOfR : ℤ → ℕ → List Bool × List Bool)
    (gp : CpucPairGen) : LeeGen :=
  let (a, iL, b, iR, bits) := gp
  let (vL, fL) := objOfL a iL
  let (vR, fR) := objOfR b iR
  let D := crsL ++ crsR
  let B := subFrontier crsL
  let arcsD := diagramAllArcsFlat D
  let cycs := khCyclesOfMatchings (cpucSubMatching crsL vL) (cpucSubMatching crsR vR)
  let v := vL ++ vR
  let fConcat := fL ++ fR
  let f := (List.range (4 * D.length)).map (fun p =>
    fConcat.getD p false ||
      match (circleOfFlat D v p).find? (fun x => B.contains (arcsD.getD x 0)) with
      | some x => khTestBit bits (khCycleIdxOfPt cycs (arcsD.getD x 0))
      | none => false)
  (v, f)


def cupkSplitGen (crsL crsR : PlanarDiagram)
    (idxOfL idxOfR : List Bool × List Bool → ℕ)
    (g : LeeGen) : CpucPairGen :=
  let (v, f) := g
  let nL := crsL.length
  let nR := crsR.length
  let vL := v.take nL
  let vR := v.drop nL
  let fL := (List.range (4 * nL)).map (fun p =>
    if cpucIsOpenOrbit crsL vL p then false else f.getD p false)
  let fR := (List.range (4 * nR)).map (fun p =>
    if cpucIsOpenOrbit crsR vR p then false else f.getD (4 * nL + p) false)
  let a := leeHomGrading crsL vL
  let b := leeHomGrading crsR vR
  let iL := idxOfL (vL, fL)
  let iR := idxOfR (vR, fR)
  let cycs := khCyclesOfMatchings (cpucSubMatching crsL vL) (cpucSubMatching crsR vR)
  let bits := cupkBitsOfPred cycs.length (fun k =>
    f.getD (cpucSubPortOfArc crsL ((cycs.getD k []).headD 0)) false)
  (a, iL, b, iR, bits)


def cupkNegBefore (D : PlanarDiagram) (t : ℕ) : ℕ :=
  ((D.take t).filter (fun c => !crossingIsPos c)).length


def cupkEtaSign (D : PlanarDiagram) (v : List Bool) : ℚ :=
  let exp := ((List.range D.length).map (fun t =>
    if v.getD t false then cupkNegBefore D t else 0)).sum
  if exp % 2 == 0 then 1 else -1


def CupkMatchingCycleAndBlockSpec (B : List ℕ) (col : ℕ → Bool) : Prop :=
  (∀ (M : KhMatching) (a : ℕ), IsBipartiteMatching B col M → a ∈ B →
    let b := khPartner M a
    b ∈ B ∧ b ≠ a ∧ col b ≠ col a ∧ khPartner M b = a ∧
    (min a b, max a b) ∈ M) ∧
  (∀ M0 M1 : KhMatching, IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
    let cycs := khCyclesOfMatchings M0 M1
    (∀ k < cycs.length,
      1 ≤ (cycs.getD k []).length ∧
      List.Pairwise (· < ·) (cycs.getD k []) ∧
      ∀ x ∈ cycs.getD k [], x ∈ B) ∧
    (∀ a ∈ B,
      khCycleIdxOfPt cycs a < cycs.length ∧
      a ∈ cycs.getD (khCycleIdxOfPt cycs a) [] ∧
      ∀ k < cycs.length, (a ∈ cycs.getD k [] ↔ k = khCycleIdxOfPt cycs a)) ∧
    (∀ a ∈ B, ∀ b ∈ B,
      (khCycleIdxOfPt cycs a = khCycleIdxOfPt cycs b ↔
        Relation.EqvGen (fun x y => khPartner M0 x = y ∨ khPartner M1 x = y) a b))) ∧
  (∀ (M MFix : KhMatching) (b0 b1 : ℕ),
    IsBipartiteMatching B col M → IsBipartiteMatching B col MFix →
    b0 < (1 <<< (khCyclesOfMatchings M MFix).length) →
    b1 < (1 <<< (khCyclesOfMatchings M MFix).length) →
    closedPairMap B M M MFix cobIdQ b0 b1 = if b0 = b1 then 1 else 0) ∧
  (∀ (M MFix : KhMatching) (a b0 b1 : ℕ),
    IsBipartiteMatching B col M → IsBipartiteMatching B col MFix → a ∈ B →
    b0 < (1 <<< (khCyclesOfMatchings M MFix).length) →
    b1 < (1 <<< (khCyclesOfMatchings M MFix).length) →
    let k := khCycleIdxOfPt (khCyclesOfMatchings M M) a
    let cycs := khCyclesOfMatchings M MFix
    let iAct := khCycleIdxOfPt cycs a
    closedPairMap B M M MFix (fun m => if m = (1 <<< k) then 1 else 0) b0 b1 =
      if khTestBit b0 iAct && !khTestBit b1 iAct &&
         (List.range cycs.length).all (fun i =>
           Nat.beq i iAct || Bool.beq (khTestBit b1 i) (khTestBit b0 i))
      then 1 else 0) ∧
  (∀ (M0 M1 MFix : KhMatching) (a0 a2 b0 b1 : ℕ),
    IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
    IsBipartiteMatching B col MFix →
    a0 ∈ B → a2 ∈ B →
    let b0_arc := khPartner M0 a0
    let b2_arc := khPartner M0 a2
    a2 ≠ a0 → a2 ≠ b0_arc →
    khPartner M1 a0 = a2 →
    khPartner M1 b0_arc = b2_arc →
    (∀ x ∈ B, x ∉ [a0, b0_arc, a2, b2_arc] → khPartner M1 x = khPartner M0 x) →
    b0 < (1 <<< (khCyclesOfMatchings M0 MFix).length) →
    b1 < (1 <<< (khCyclesOfMatchings M1 MFix).length) →
    let cBot := khCyclesOfMatchings M0 MFix
    let cTop := khCyclesOfMatchings M1 MFix
    let i0 := khCycleIdxOfPt cBot a0
    let i2 := khCycleIdxOfPt cBot a2
    let j0 := khCycleIdxOfPt cTop a0
    let j1 := khCycleIdxOfPt cTop b0_arc
    let passiveOk : Bool := (List.range cBot.length).all (fun i =>
      Nat.beq i i0 || Nat.beq i i2 ||
        Bool.beq (khTestBit b1 (khCycleIdxOfPt cTop ((cBot.getD i []).headD 0)))
                 (khTestBit b0 i))
    (∀ x ∈ B, khCycleIdxOfPt cBot x ≠ i0 → khCycleIdxOfPt cBot x ≠ i2 →
      cTop.getD (khCycleIdxOfPt cTop x) [] = cBot.getD (khCycleIdxOfPt cBot x) []) ∧
    (i0 ≠ i2 →
      j0 = j1 ∧
      (∀ x : ℕ, x ∈ cTop.getD j0 [] ↔ x ∈ cBot.getD i0 [] ∨ x ∈ cBot.getD i2 []) ∧
      closedPairMap B M0 M1 MFix cobIdQ b0 b1 =
        if passiveOk && (khTestBit b0 i0 || khTestBit b0 i2) &&
           Bool.beq (khTestBit b1 j0) (khTestBit b0 i0 && khTestBit b0 i2)
        then 1 else 0) ∧
    (i0 = i2 →
      j0 ≠ j1 ∧
      (∀ x : ℕ, x ∈ cBot.getD i0 [] ↔ x ∈ cTop.getD j0 [] ∨ x ∈ cTop.getD j1 []) ∧
      closedPairMap B M0 M1 MFix cobIdQ b0 b1 =
        if passiveOk &&
           (if khTestBit b0 i0 then !Bool.beq (khTestBit b1 j0) (khTestBit b1 j1)
            else !khTestBit b1 j0 && !khTestBit b1 j1)
        then 1 else 0))


def CupkGluedOrbitAndGenSpec (crsL crsR : PlanarDiagram) (csign : List Bool)
    (objOfL objOfR : ℤ → ℕ → List Bool × List Bool)
    (idxOfL idxOfR : List Bool × List Bool → ℕ) : Prop :=
  let D := crsL ++ crsR
  let nL := crsL.length
  let nR := crsR.length
  let B := subFrontier crsL
  let colL := subFrontierCol crsL (csign.take nL)
  let UL := khScanUnreduced crsL
  let UR := khScanUnreduced crsR
  DiagramCircleSpec D ∧
  (∀ (v : List Bool) (r : ℕ), v.length = D.length → r < D.length → v.getD r false = false →
    BinaryCircleSurgery D D v (v.set r true) (4 * r) (4 * r + 2) (4 * r) (4 * r + 1)) ∧
  UL.frontier = B ∧
  subFrontier crsR = B ∧
  IsBipartiteFrontier B colL ∧
  (∀ vL : List Bool, vL.length = nL → IsBipartiteMatching B colL (cpucSubMatching crsL vL)) ∧
  (∀ vR : List Bool, vR.length = nR → IsBipartiteMatching B colL (cpucSubMatching crsR vR)) ∧
  (∀ (vL vR : List Bool), vL.length = nL → vR.length = nR →
    let v := vL ++ vR
    let ML := cpucSubMatching crsL vL
    let MR := cpucSubMatching crsR vR
    let cycs := khCyclesOfMatchings ML MR
    khCyclesOfMatchings MR ML = cycs ∧
    (∀ p < 4 * nL,
      (cpucIsOpenOrbit crsL vL p = false →
        (∀ x : ℕ, x ∈ circleOfFlat D v p ↔ x ∈ circleOfFlat crsL vL p)) ∧
      (cpucIsOpenOrbit crsL vL p = true →
        ∀ a ∈ B, cpucSubPortOfArc crsL a ∈ circleOfFlat crsL vL p →
          let k := khCycleIdxOfPt cycs a
          ∀ x : ℕ, x ∈ circleOfFlat D v p ↔
            (∃ b ∈ cycs.getD k [],
              x ∈ circleOfFlat crsL vL (cpucSubPortOfArc crsL b) ∨
              ∃ y ∈ circleOfFlat crsR vR (cpucSubPortOfArc crsR b), x = 4 * nL + y))) ∧
    (∀ pR < 4 * nR,
      (cpucIsOpenOrbit crsR vR pR = false →
        (∀ x : ℕ, x ∈ circleOfFlat D v (4 * nL + pR) ↔
          ∃ y ∈ circleOfFlat crsR vR pR, x = 4 * nL + y)) ∧
      (cpucIsOpenOrbit crsR vR pR = true →
        ∀ a ∈ B, cpucSubPortOfArc crsR a ∈ circleOfFlat crsR vR pR →
          let k := khCycleIdxOfPt cycs a
          ∀ x : ℕ, x ∈ circleOfFlat D v (4 * nL + pR) ↔
            (∃ b ∈ cycs.getD k [],
              x ∈ circleOfFlat crsL vL (cpucSubPortOfArc crsL b) ∨
              ∃ y ∈ circleOfFlat crsR vR (cpucSubPortOfArc crsR b), x = 4 * nL + y)))) ∧
  (∀ q h : ℤ,
    (cpucPairGenList UL UR q h).Nodup ∧
    (∀ gp : CpucPairGen, gp ∈ cpucPairGenList UL UR q h ↔
      let (a, iL, b, iR, bits) := gp
      let (ML, qL) := (khGetObjs UL a).getD iL ([], 0)
      let (MR, qR) := (khGetObjs UR b).getD iR ([], 0)
      let c := (khCyclesOfMatchings ML MR).length
      b = h - a ∧
      iL < (khGetObjs UL a).length ∧
      iR < (khGetObjs UR b).length ∧
      bits < (1 <<< c) ∧
      qL + qR + 2 * (khPopcount bits : ℤ) - (c : ℤ) = q) ∧
    (∀ gp ∈ cpucPairGenList UL UR q h,
      let (a, iL, b, iR, bits) := gp
      let (vL, fL) := objOfL a iL
      let (vR, fR) := objOfR b iR
      let cycs := khCyclesOfMatchings (cpucSubMatching crsL vL) (cpucSubMatching crsR vR)
      let g := cupkGlueGen crsL crsR objOfL objOfR gp
      g ∈ allValidLeeGens D ∧
      leeHomGrading D g.1 = h ∧
      leeQuantumGrading D g = q ∧
      g.1 = vL ++ vR ∧
      (∀ p < 4 * nL, g.2.getD p false =
        if cpucIsOpenOrbit crsL vL p then
          khTestBit bits (khCycleIdxOfPt cycs (cpucOrbitBdryArc crsL vL p))
        else fL.getD p false) ∧
      (∀ pR < 4 * nR, g.2.getD (4 * nL + pR) false =
        if cpucIsOpenOrbit crsR vR pR then
          khTestBit bits (khCycleIdxOfPt cycs (cpucOrbitBdryArc crsR vR pR))
        else fR.getD pR false) ∧
      cupkSplitGen crsL crsR idxOfL idxOfR g = gp) ∧
    (∀ g ∈ allValidLeeGens D,
      leeHomGrading D g.1 = h → leeQuantumGrading D g = q →
      cupkSplitGen crsL crsR idxOfL idxOfR g ∈ cpucPairGenList UL UR q h ∧
      cupkGlueGen crsL crsR objOfL objOfR (cupkSplitGen crsL crsR idxOfL idxOfR g) = g))

def khauBlockDescs (B : List ℕ) (c : Crossing) (objs : List (KhMatching × ℤ)) (res : Bool) :
    List (Bool × ℕ × ℕ) :=
  (List.range objs.length).flatMap (fun idx =>
    let M := (objs.getD idx ([], 0)).1
    let lCnt := (khSmoothCrossing B M c res).loops.length
    (List.range (1 <<< lCnt)).map (fun bits => (res, idx, bits)))


def khauDegDescs (B : List ℕ) (c : Crossing) (T : KhTangleComplex) (nh : ℤ) :
    List (Bool × ℕ × ℕ) :=
  let h0 : ℤ := if c.2.2.2.2 then 0 else -1
  let a : ℤ := nh - h0
  khauBlockDescs B c (khGetObjs T (a - 1)) true ++
    khauBlockDescs B c (khGetObjs T a) false


def khauObjOfDesc (B : List ℕ) (c : Crossing) (T : KhTangleComplex) (nh : ℤ)
    (desc : Bool × ℕ × ℕ) : KhMatching × ℤ :=
  let (h0, q0, _, q1) : ℤ × ℤ × ℤ × ℤ :=
    if c.2.2.2.2 then (0, 1, 1, 2) else (-1, -2, 0, -1)
  let a : ℤ := nh - h0
  let (res, idx, bits) := desc
  let hSrc : ℤ := if res then a - 1 else a
  let dq : ℤ := if res then q1 else q0
  let (M, q) := (khGetObjs T hSrc).getD idx ([], 0)
  let sm := khSmoothCrossing B M c res
  let lCnt := sm.loops.length
  (sm.mNew, q + dq + 2 * (khPopcount bits : ℤ) - (lCnt : ℤ))


def khauDiffModel (B : List ℕ) (c : Crossing) (T : KhTangleComplex)
    (nh : ℤ) (u v : ℕ) : ℕ → ℚ :=
  let h0 : ℤ := if c.2.2.2.2 then 0 else -1
  let a : ℤ := nh - h0
  let (res_u, idx_u, b_u) := (khauDegDescs B c T nh).getD u (false, 0, 0)
  let (res_v, idx_v, b_v) := (khauDegDescs B c T (nh + 1)).getD v (false, 0, 0)
  if res_u then
    if res_v then
      let M0 := ((khGetObjs T (a - 1)).getD idx_u ([], 0)).1
      let M1 := ((khGetObjs T a).getD idx_v ([], 0)).1
      horizAttachMap B c true M0 M1 (tangleDiffEntry T (a - 1) idx_u idx_v) b_u b_v
    else
      fun _ => 0
  else
    if res_v then
      if idx_u = idx_v then
        let M := ((khGetObjs T a).getD idx_u ([], 0)).1
        let sgn : ℚ := if khIntEven a then 1 else -1
        fun outM => sgn * horizSaddleMap B c M b_u b_v outM
      else
        fun _ => 0
    else
      let M0 := ((khGetObjs T a).getD idx_u ([], 0)).1
      let M1 := ((khGetObjs T (a + 1)).getD idx_v ([], 0)).1
      horizAttachMap B c false M0 M1 (tangleDiffEntry T a idx_u idx_v) b_u b_v


def khauLiftMor (B : List ℕ) (c : Crossing) (T_src T_tgt : KhTangleComplex)
    (Φ : ℤ → ℕ → ℕ → ℕ → ℚ) (isHom : Bool) (nh : ℤ) (u v : ℕ) : ℕ → ℚ :=
  let h0 : ℤ := if c.2.2.2.2 then 0 else -1
  let nhTgt : ℤ := if isHom then nh - 1 else nh
  let descs_u := khauDegDescs B c T_src nh
  let descs_v := khauDegDescs B c T_tgt nhTgt
  if u < descs_u.length ∧ v < descs_v.length then
    let (res_u, idx_u, b_u) := descs_u.getD u (false, 0, 0)
    let (res_v, idx_v, b_v) := descs_v.getD v (false, 0, 0)
    if Bool.beq res_u res_v then
      let a : ℤ := nh - h0
      let hSrc : ℤ := if res_u then a - 1 else a
      let hTgt : ℤ := if isHom then hSrc - 1 else hSrc
      let M0 := ((khGetObjs T_src hSrc).getD idx_u ([], 0)).1
      let M1 := ((khGetObjs T_tgt hTgt).getD idx_v ([], 0)).1
      horizAttachMap B c res_u M0 M1 (Φ hSrc idx_u idx_v) b_u b_v
    else
      fun _ => 0
  else
    fun _ => 0


def KhauUnreducedModel (B B' : List ℕ) (c : Crossing) (T T' : KhTangleComplex) : Prop :=
  T'.frontier = B' ∧
  List.Pairwise (fun d1 d2 => d1.h < d2.h) T'.degs ∧
  (∀ d ∈ T'.degs, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)) ∧
  (∀ nh : ℤ, khGetObjs T' nh = (khauDegDescs B c T nh).map (khauObjOfDesc B c T nh)) ∧
  (∀ nh : ℤ,
    ((khGetDiff T' nh).map Prod.fst).Nodup ∧
    ∀ e ∈ khGetDiff T' nh,
      e.1.1 < (khGetObjs T' nh).length ∧
      e.1.2 < (khGetObjs T' (nh + 1)).length ∧
      e.2 ≠ [] ∧
      (e.2.map Prod.fst).Nodup ∧
      (∀ mv ∈ e.2, IsWfFrac mv.2 ∧ khFracIsZero mv.2 = false)) ∧
  (∀ nh : ℤ, ∀ u < (khGetObjs T' nh).length, ∀ v < (khGetObjs T' (nh + 1)).length,
    tangleDiffEntry T' nh u v = khauDiffModel B c T nh u v)

def khBuildElimSubComplex (T : KhTangleComplex) (h : ℤ)
    (aliveS aliveT : KhNatTrie Bool)
    (outFinal : KhNatTrie (KhNatTrie KhCobLinComb)) : KhTangleComplex :=
  let oH := khGetObjs T h
  let oH1 := khGetObjs T (h + 1)
  let nS := oH.length
  let nT := oH1.length
  let (sMap, newOHRev) := (List.range nS).foldl (fun (mp, lst) s =>
    if (khTrieGet aliveS s).getD false then
      match oH[s]? with
      | some obj => (khTrieSet mp s (some lst.length), obj :: lst)
      | none => (mp, lst)
    else (mp, lst)) (.empty, [])
  let newOH := newOHRev.reverse
  let (tMap, newOH1Rev) := (List.range nT).foldl (fun (mp, lst) t =>
    if (khTrieGet aliveT t).getD false then
      match oH1[t]? with
      | some obj => (khTrieSet mp t (some lst.length), obj :: lst)
      | none => (mp, lst)
    else (mp, lst)) (.empty, [])
  let newOH1 := newOH1Rev.reverse
  let newDH := (khTrieToList outFinal).flatMap (fun (s, rTrie) =>
    match khTrieGet sMap s with
    | none => []
    | some ns =>
        (khTrieToList rTrie).filterMap (fun (t, lc) =>
          match khTrieGet tMap t with
          | some nt => if lc.isEmpty then none else some ((ns, nt), lc)
          | none => none))
  let dHm1 := (khGetDiff T (h - 1)).filterMap (fun ((a, b), lc) =>
    (khTrieGet sMap b).map (fun nb => ((a, nb), lc)))
  let dHp1 := (khGetDiff T (h + 1)).filterMap (fun ((a, b), lc) =>
    (khTrieGet tMap a).map (fun na => ((na, b), lc)))
  let degs1 := khSetDeg T.degs (h - 1) (khGetObjs T (h - 1)) dHm1
  let degs2 := khSetDeg degs1 h newOH newDH
  let degs3 := khSetDeg degs2 (h + 1) newOH1 dHp1
  { T with degs := degs3 }


def ValidTanglePreComplex (B : List ℕ) (col : ℕ → Bool) (T : KhTangleComplex) : Prop :=
  T.frontier = B ∧
  IsBipartiteFrontier B col ∧
  List.Pairwise (fun d1 d2 => d1.h < d2.h) T.degs ∧
  (∀ d ∈ T.degs, ¬(d.objs.isEmpty = true ∧ d.diff.isEmpty = true)) ∧
  (∀ h : ℤ, ∀ obj ∈ khGetObjs T h, IsBipartiteMatching B col obj.1) ∧
  (∀ h : ℤ,
    ((khGetDiff T h).map Prod.fst).Nodup ∧
    (∀ e ∈ khGetDiff T h,
      e.1.1 < (khGetObjs T h).length ∧
      e.1.2 < (khGetObjs T (h + 1)).length ∧
      e.2 ≠ [] ∧
      (e.2.map Prod.fst).Nodup ∧
      (∀ mv ∈ e.2, IsWfFrac mv.2 ∧ khFracIsZero mv.2 = false) ∧
      IsDegZeroCob B
        ((khGetObjs T h).getD e.1.1 ([], 0)).1
        ((khGetObjs T (h + 1)).getD e.1.2 ([], 0)).1
        ((khGetObjs T h).getD e.1.1 ([], 0)).2
        ((khGetObjs T (h + 1)).getD e.1.2 ([], 0)).2
        (evalCobLc e.2)))


def evalOutTrie (outF : KhNatTrie (KhNatTrie KhCobLinComb)) (s t m : ℕ) : ℚ :=
  match khTrieGet2 outF s t with
  | some lc => evalCobLc lc m
  | none => 0


def ElimTrieState (B : List ℕ) (T : KhTangleComplex) (h : ℤ)
    (aliveS aliveT : KhNatTrie Bool)
    (outF inT : KhNatTrie (KhNatTrie KhCobLinComb)) : Prop :=
  let oH := khGetObjs T h
  let oH1 := khGetObjs T (h + 1)
  IsCanonicalTrie aliveS ∧
  IsCanonicalTrie aliveT ∧
  (∀ s b, khTrieGet aliveS s = some b → s < oH.length ∧ b = true) ∧
  (∀ t b, khTrieGet aliveT t = some b → t < oH1.length ∧ b = true) ∧
  IsCanonicalTrie2 outF ∧
  IsCanonicalTrie2 inT ∧
  (∀ s t, khTrieGet2 inT t s = khTrieGet2 outF s t) ∧
  (∀ s t lc, khTrieGet2 outF s t = some lc →
    khTrieGet aliveS s = some true ∧
    khTrieGet aliveT t = some true ∧
    lc ≠ [] ∧
    (lc.map Prod.fst).Nodup ∧
    (∀ mv ∈ lc, IsWfFrac mv.2 ∧ khFracIsZero mv.2 = false) ∧
    IsDegZeroCob B
      (oH.getD s ([], 0)).1 (oH1.getD t ([], 0)).1
      (oH.getD s ([], 0)).2 (oH1.getD t ([], 0)).2
      (evalCobLc lc))


def IsSchurTrieStep (B : List ℕ) (T : KhTangleComplex) (h : ℤ)
    (st₁ st₂ : KhNatTrie Bool × KhNatTrie Bool × KhNatTrie (KhNatTrie KhCobLinComb)) : Prop :=
  let oH := khGetObjs T h
  let oH1 := khGetObjs T (h + 1)
  let (aliveS, aliveT, outF) := st₁
  let (aliveS', aliveT', outF') := st₂
  (∃ inT₁, ElimTrieState B T h aliveS aliveT outF inT₁) ∧
  (∃ inT₂, ElimTrieState B T h aliveS' aliveT' outF' inT₂) ∧
  ∃ (s0 t0 : ℕ) (phiQ : ℚ),
    khTrieGet aliveS s0 = some true ∧
    khTrieGet aliveT t0 = some true ∧
    oH.getD s0 ([], 0) = oH1.getD t0 ([], 0) ∧
    phiQ ≠ 0 ∧
    (∀ m : ℕ, evalOutTrie outF s0 t0 m = phiQ * cobIdQ m) ∧
    (∀ s : ℕ, khTrieGet aliveS' s = if s = s0 then none else khTrieGet aliveS s) ∧
    (∀ t : ℕ, khTrieGet aliveT' t = if t = t0 then none else khTrieGet aliveT t) ∧
    (∀ s t m : ℕ, s ≠ s0 → t ≠ t0 →
      evalOutTrie outF' s t m =
        evalOutTrie outF s t m -
          phiQ⁻¹ * cobCompQ (oH.getD s ([], 0)).1 (oH.getD s0 ([], 0)).1 (oH1.getD t ([], 0)).1
            (evalOutTrie outF s t0) (evalOutTrie outF s0 t) m)

def cpucUstNodePort (crs : PlanarDiagram) (nd : ℕ) : ℕ :=
  let bPrev := subFrontier crs
  if nd < bPrev.length then cpucSubPortOfArc crs (bPrev.getD nd 0)
  else 4 * crs.length + (nd - bPrev.length)


def cpucUstMatchAdj (B : List ℕ) (M : KhMatching) (res : Bool) (nd : ℕ) : ℕ :=
  let kB := B.length
  if Nat.blt nd kB then
    let u := B.getD nd 0
    ((List.range kB).find? (fun i => Nat.beq (B.getD i 0) (khPartner M u))).getD 0
  else
    let j := nd - kB
    let j' :=
      if res then
        match j with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
      else
        match j with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
    kB + j'


def cpucUstExtLabel (crs : PlanarDiagram) (c : Crossing)
    (v f_prev : List Bool) (res : Bool) (bits : ℕ) : List Bool :=
  let m := crs.length
  let crs' := crs ++ [c]
  let v' := v ++ [res]
  let sm := khSmoothCrossing (subFrontier crs) (cpucSubMatching crs v) c res
  (List.range (4 * (m + 1))).map (fun p =>
    if p < 4 * m && !cpucIsOpenOrbit crs v p then
      f_prev.getD p false
    else
      match (List.range sm.loops.length).find? (fun i =>
        sameCircleFlat crs' v'
          (cpucUstNodePort crs ((sm.loops.getD i []).headD 0)) p) with
      | some i => khTestBit bits i
      | none => false)


def cpucUstProjBits (crs : PlanarDiagram) (c : Crossing) (v' f' : List Bool) : ℕ :=
  let m := crs.length
  let v := v'.take m
  let res := v'.getD m false
  let sm := khSmoothCrossing (subFrontier crs) (cpucSubMatching crs v) c res
  khSumNatList (((List.range sm.loops.length).filter (fun i =>
    f'.getD (cpucUstNodePort crs ((sm.loops.getD i []).headD 0)) false)).map (fun i => 1 <<< i))


def cpucUstActDots (D_sub : PlanarDiagram) (w g0 w' g1 : List Bool) (r : ℕ) : ℕ :=
  let p0 := 4 * r
  let p1 := 4 * r + 1
  let p2 := 4 * r + 2
  let dIn0 := if !cpucIsOpenOrbit D_sub w p0 && !g0.getD p0 false then 1 else 0
  let dIn2 :=
    if !sameCircleFlat D_sub w p0 p2 && !cpucIsOpenOrbit D_sub w p2 && !g0.getD p2 false then 1
    else 0
  let dOut0 := if !cpucIsOpenOrbit D_sub w' p0 && g1.getD p0 false then 1 else 0
  let dOut1 :=
    if sameCircleFlat D_sub w p0 p2 && !cpucIsOpenOrbit D_sub w' p1 && g1.getD p1 false then 1
    else 0
  dIn0 + dIn2 + dOut0 + dOut1


def CpucUstPassiveAgree (D_sub : PlanarDiagram) (w g0 g1 : List Bool) (r : ℕ) : Prop :=
  ∀ q < 4 * D_sub.length,
    cpucIsOpenOrbit D_sub w q = false →
    q ∉ circleOfFlat D_sub w (4 * r) →
    q ∉ circleOfFlat D_sub w (4 * r + 2) →
    g1.getD q false = g0.getD q false


def CpucUstSmoothBridgeSpec (crs : PlanarDiagram) (c : Crossing) : Prop :=
  let m := crs.length
  let crs' := crs ++ [c]
  let bPrev := subFrontier crs
  let bNew := subFrontier crs'
  let kB := bPrev.length
  let nNodes := kB + 4
  let nodeLbl := bPrev ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1]
  let ι := cpucUstNodePort crs
  let smBase := khSmoothCrossing bPrev [] c false
  let glues := smBase.glues
  let openPairs := smBase.openPairs
  let openNds := openPairs.map Prod.snd
  let ndOfLbl (lbl : ℕ) : ℕ := ((openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0
  List.Pairwise (· < ·) bPrev ∧
  List.Pairwise (· < ·) bNew ∧
  (∀ nd < nNodes,
    ι nd < 4 * (m + 1) ∧
    (diagramAllArcsFlat crs').getD (ι nd) 0 = nodeLbl.getD nd 0) ∧
  (∀ nd1 < nNodes, ∀ nd2 < nNodes, ι nd1 = ι nd2 → nd1 = nd2) ∧
  (∀ p < 4 * (m + 1), (∃ nd < nNodes, ι nd = p) ↔ (4 * m ≤ p ∨ sigmaArcFlat crs p = p)) ∧
  (∀ p < 4 * m, sigmaArcFlat crs p ≠ p → sigmaArcFlat crs' p = sigmaArcFlat crs p) ∧
  (∀ (M : KhMatching) (res : Bool),
    (khSmoothCrossing bPrev M c res).glues = glues ∧
    (khSmoothCrossing bPrev M c res).openPairs = openPairs ∧
    (khSmoothCrossing bPrev M c res).bNew = bNew) ∧
  openPairs.map Prod.fst = bNew ∧
  glues.Nodup ∧
  openNds.Nodup ∧
  (glues.flatMap (fun g => [g.1, g.2]) ++ openNds).Perm (List.range nNodes) ∧
  (∀ g ∈ glues,
    g.1 < g.2 ∧ kB ≤ g.2 ∧ g.2 < nNodes ∧
    sigmaArcFlat crs' (ι g.1) = ι g.2 ∧
    sigmaArcFlat crs' (ι g.2) = ι g.1) ∧
  (∀ lbl ∈ bNew,
    (lbl, ndOfLbl lbl) ∈ openPairs ∧
    ndOfLbl lbl < nNodes ∧
    ndOfLbl lbl ∈ openNds ∧
    ι (ndOfLbl lbl) = cpucSubPortOfArc crs' lbl ∧
    sigmaArcFlat crs' (ι (ndOfLbl lbl)) = ι (ndOfLbl lbl)) ∧
  (∀ p ∈ openPairs, p.1 ∈ bNew ∧ p.2 = ndOfLbl p.1) ∧
  (∀ x < 4 * (m + 1), sigmaArcFlat crs' x = x ↔ ∃ lbl ∈ bNew, x = ι (ndOfLbl lbl)) ∧
  (∀ (v : List Bool) (res : Bool), v.length = m →
    let v' := v ++ [res]
    let M := cpucSubMatching crs v
    let sm := khSmoothCrossing bPrev M c res
    let μ := cpucUstMatchAdj bPrev M res
    let R_sm (u w : ℕ) : Prop :=
      u < nNodes ∧ w < nNodes ∧ (μ u = w ∨ (u, w) ∈ glues ∨ (w, u) ∈ glues)
    sm.mNew = cpucSubMatching crs' v' ∧
    (∀ nd < nNodes, μ nd < nNodes ∧ μ (μ nd) = nd ∧ μ nd ≠ nd) ∧
    (∀ nd < kB,
      μ nd < kB ∧
      bPrev.getD (μ nd) 0 = khPartner M (bPrev.getD nd 0) ∧
      ι (μ nd) ∈ circleOfFlat crs v (ι nd)) ∧
    (∀ q < 4 * m, cpucIsOpenOrbit crs v q = false →
      (∀ x : ℕ, x ∈ circleOfFlat crs' v' q ↔ x ∈ circleOfFlat crs v q) ∧
      cpucIsOpenOrbit crs' v' q = false) ∧
    (∀ nd < kB, ∀ x ∈ circleOfFlat crs v (ι nd), x ∈ circleOfFlat crs' v' (ι nd)) ∧
    (∀ nd0 < nNodes, ∀ nd1 < nNodes,
      ι nd1 ∈ circleOfFlat crs' v' (ι nd0) ↔ Relation.EqvGen R_sm nd0 nd1) ∧
    (∀ nd0 < nNodes, ∀ x < 4 * (m + 1),
      x ∈ circleOfFlat crs' v' (ι nd0) ↔
        (∃ nd < kB, Relation.EqvGen R_sm nd0 nd ∧ x ∈ circleOfFlat crs v (ι nd)) ∨
        (∃ nd, kB ≤ nd ∧ nd < nNodes ∧ Relation.EqvGen R_sm nd0 nd ∧ x = ι nd)) ∧
    (∀ i < sm.loops.length,
      sm.loops.getD i [] ≠ [] ∧
      List.Pairwise (· < ·) (sm.loops.getD i []) ∧
      (∀ nd ∈ sm.loops.getD i [], nd < nNodes ∧ nd ∉ openNds) ∧
      (∃ nd ∈ sm.loops.getD i [], kB ≤ nd) ∧
      (∀ nd < nNodes,
        nd ∈ sm.loops.getD i [] ↔ Relation.EqvGen R_sm ((sm.loops.getD i []).headD 0) nd) ∧
      cpucIsOpenOrbit crs' v' (ι ((sm.loops.getD i []).headD 0)) = false) ∧
    (∀ i < sm.loops.length, ∀ j < sm.loops.length, i ≠ j →
      sameCircleFlat crs' v'
        (ι ((sm.loops.getD i []).headD 0))
        (ι ((sm.loops.getD j []).headD 0)) = false) ∧
    (∀ nd < nNodes,
      (cpucIsOpenOrbit crs' v' (ι nd) = false ↔ ∃ i < sm.loops.length, nd ∈ sm.loops.getD i []) ∧
      (cpucIsOpenOrbit crs' v' (ι nd) = true ↔ ∃ lbl ∈ bNew, Relation.EqvGen R_sm nd (ndOfLbl lbl))) ∧
    (cpucIntCircleReps crs v).Nodup ∧
    (cpucIntCircleReps crs' v').Nodup ∧
    (∀ r0 ∈ cpucIntCircleReps crs v,
      r0 ∈ cpucIntCircleReps crs' v' ∧
      ∀ i < sm.loops.length,
        sameCircleFlat crs' v' (ι ((sm.loops.getD i []).headD 0)) r0 = false) ∧
    (∀ r' ∈ cpucIntCircleReps crs' v', r' ∉ cpucIntCircleReps crs v →
      ∃ i < sm.loops.length,
        sameCircleFlat crs' v' (ι ((sm.loops.getD i []).headD 0)) r' = true) ∧
    (∀ i < sm.loops.length,
      ∃ r' ∈ cpucIntCircleReps crs' v',
        r' ∉ cpucIntCircleReps crs v ∧
        sameCircleFlat crs' v' (ι ((sm.loops.getD i []).headD 0)) r' = true))


def CpucUstExtEvalSpec (crs : PlanarDiagram) (c : Crossing) : Prop :=
  let m := crs.length
  let crs' := crs ++ [c]
  let bPrev := subFrontier crs
  let isPos := c.2.2.2.2
  let h0 : ℤ := if isPos then 0 else -1
  let q0 : ℤ := if isPos then 1 else -2
  let h1 : ℤ := if isPos then 1 else 0
  let q1 : ℤ := if isPos then 2 else -1
  (∀ (v f_prev : List Bool) (res : Bool) (bits : ℕ),
    IsCpucSubLabeling crs v f_prev →
    let sm := khSmoothCrossing bPrev (cpucSubMatching crs v) c res
    bits < (1 <<< sm.loops.length) →
    let v' := v ++ [res]
    let f' := cpucUstExtLabel crs c v f_prev res bits
    let dh := if res then h1 else h0
    let dq := if res then q1 else q0
    IsCpucSubLabeling crs' v' f' ∧
    leeHomGrading crs' v' = leeHomGrading crs v + dh ∧
    sm.mNew = cpucSubMatching crs' v' ∧
    cpucSubQ crs' v' f' =
      cpucSubQ crs v f_prev + dq + 2 * (khPopcount bits : ℤ) - (sm.loops.length : ℤ) ∧
    cpucUstProjSubLabel crs v f' = f_prev ∧
    cpucUstProjBits crs c v' f' = bits ∧
    (∀ q < 4 * m, cpucIsOpenOrbit crs v q = false → f'.getD q false = f_prev.getD q false) ∧
    (∀ i < sm.loops.length, ∀ x ∈ circleOfFlat crs' v'
        (cpucUstNodePort crs ((sm.loops.getD i []).headD 0)),
      f'.getD x false = khTestBit bits i)) ∧
  (∀ v' f' : List Bool, IsCpucSubLabeling crs' v' f' →
    let v := v'.take m
    let res := v'.getD m false
    let f_prev := cpucUstProjSubLabel crs v f'
    let bits := cpucUstProjBits crs c v' f'
    let sm := khSmoothCrossing bPrev (cpucSubMatching crs v) c res
    v' = v ++ [res] ∧
    IsCpucSubLabeling crs v f_prev ∧
    bits < (1 <<< sm.loops.length) ∧
    cpucUstExtLabel crs c v f_prev res bits = f')


def CpucUstDotLawSpec (D_sub : PlanarDiagram) : Prop :=
  let n := D_sub.length
  let B := subFrontier D_sub
  ∀ (w g0 w' g1 : List Bool) (r mMask : ℕ),
    IsCpucSubLabeling D_sub w g0 →
    IsCpucSubLabeling D_sub w' g1 →
    r < n →
    w.getD r false = false →
    w' = w.set r true →
    let p0 := 4 * r
    let p2 := 4 * r + 2
    let negBefore := ((D_sub.take r).filter (fun x => !crossingIsPos x)).length
    let onesBefore := ((w.take r).filter (fun b => b)).length
    let sgn : ℤ := if (onesBefore + negBefore) % 2 == 0 then 1 else -1
    let M0 := cpucSubMatching D_sub w
    let M1 := cpucSubMatching D_sub w'
    let c01 := khCyclesOfMatchings M0 M1
    let D_act := cpucUstActDots D_sub w g0 w' g1 r
    (¬CpucUstPassiveAgree D_sub w g0 g1 r →
      cpucSubEdgeCoeff D_sub w g0 w' g1 r mMask = 0) ∧
    (CpucUstPassiveAgree D_sub w g0 g1 r →
      cpucIsOpenOrbit D_sub w p0 = false →
      cpucIsOpenOrbit D_sub w p2 = false →
      cpucSubEdgeCoeff D_sub w g0 w' g1 r mMask =
        if D_act = 1 ∧ mMask = 0 then sgn else 0) ∧
    (CpucUstPassiveAgree D_sub w g0 g1 r →
      (cpucIsOpenOrbit D_sub w p0 = true ∨ cpucIsOpenOrbit D_sub w p2 = true) →
      let a_act :=
        if cpucIsOpenOrbit D_sub w p0 then cpucOrbitBdryArc D_sub w p0
        else cpucOrbitBdryArc D_sub w p2
      let k_act := khCycleIdxOfPt c01 a_act
      k_act < c01.length ∧
      (∀ a ∈ B,
        cpucSubPortOfArc D_sub a ∈ circleOfFlat D_sub w p0 ∨
        cpucSubPortOfArc D_sub a ∈ circleOfFlat D_sub w p2 →
        khCycleIdxOfPt c01 a = k_act) ∧
      (∀ a ∈ B,
        cpucSubPortOfArc D_sub a ∉ circleOfFlat D_sub w p0 →
        cpucSubPortOfArc D_sub a ∉ circleOfFlat D_sub w p2 →
        khPartner M1 a = khPartner M0 a ∧ khCycleIdxOfPt c01 a ≠ k_act) ∧
      cpucSubEdgeCoeff D_sub w g0 w' g1 r mMask =
        if D_act ≤ 1 ∧ mMask = (if D_act = 1 then 1 <<< k_act else 0) then sgn else 0)

def chdNodeCol (B : List ℕ) (col : ℕ → Bool) (s : Bool) (nd : ℕ) : Bool :=
  if nd < B.length then col (B.getD nd 0)
  else Bool.beq s (Nat.beq ((nd - B.length) % 2) 0)


def chdMatchAdj (B : List ℕ) (M : KhMatching) (res : Bool) (nd : ℕ) : ℕ :=
  let kB := B.length
  if Nat.blt nd kB then
    let u := B.getD nd 0
    ((List.range kB).find? (fun i => Nat.beq (B.getD i 0) (khPartner M u))).getD 0
  else
    let j := nd - kB
    let j' :=
      if res then
        match j with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
      else
        match j with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
    kB + j'


def chdCrossingPorts (B : List ℕ) (c : Crossing) : List (ℕ × ℕ) × List (ℕ × ℕ) :=
  let kB := B.length
  let nNodes := kB + 4
  let cArcs := [c.1, c.2.1, c.2.2.1, c.2.2.2.1]
  let nodeLbl : List ℕ := B ++ cArcs
  let distinctLbls := khDedupSortedNat (sortNatList nodeLbl)
  distinctLbls.foldl (fun (gs, ops) lbl =>
    let occs := (List.range nNodes).filter (fun nd => Nat.beq (nodeLbl.getD nd 0) lbl)
    match occs with
    | [n1, n2] => (gs ++ [(n1, n2)], ops)
    | [n1] => (gs, ops ++ [(lbl, n1)])
    | _ => (gs, ops)) ([], [])


def chdClosePartner (B : List ℕ) (c : Crossing) (sm : KhSmoothData) (nd : ℕ) : ℕ :=
  let (glues, openPairs) := chdCrossingPorts B c
  match glues.find? (fun p => Nat.beq p.1 nd || Nat.beq p.2 nd) with
  | some (n1, n2) => if Nat.beq n1 nd then n2 else n1
  | none =>
      let lbl := ((openPairs.find? (fun p => Nat.beq p.2 nd)).map Prod.fst).getD 0
      let lbl' := khPartner sm.mNew lbl
      ((openPairs.find? (fun p => Nat.beq p.1 lbl')).map Prod.snd).getD nd


def ChdSmoothSpec (B : List ℕ) (col : ℕ → Bool) (c : Crossing) (s : Bool)
    (bNew : List ℕ) (col' : ℕ → Bool) : Prop :=
  let kB := B.length
  let nNodes := kB + 4
  let glues := (chdCrossingPorts B c).1
  let openPairs := (chdCrossingPorts B c).2
  let openNds := openPairs.map Prod.snd
  let ndOfLbl (lbl : ℕ) : ℕ := ((openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0
  openPairs.map Prod.fst = bNew ∧
  glues.Nodup ∧
  openNds.Nodup ∧
  (∀ p ∈ glues, p.1 < p.2 ∧ p.2 < nNodes ∧
    chdNodeCol B col s p.1 ≠ chdNodeCol B col s p.2) ∧
  (∀ p ∈ openPairs, p.2 < nNodes ∧ col' p.1 = chdNodeCol B col s p.2) ∧
  (glues.flatMap (fun p => [p.1, p.2]) ++ openNds).Perm (List.range nNodes) ∧
  (∀ lbl ∈ bNew, (lbl, ndOfLbl lbl) ∈ openPairs ∧ ndOfLbl lbl < nNodes ∧
    ndOfLbl lbl ∈ openNds ∧ col' lbl = chdNodeCol B col s (ndOfLbl lbl)) ∧
  (∀ lbl₁ ∈ bNew, ∀ lbl₂ ∈ bNew, ndOfLbl lbl₁ = ndOfLbl lbl₂ → lbl₁ = lbl₂) ∧
  (∀ nd ∈ openNds, ∃ lbl ∈ bNew, ndOfLbl lbl = nd) ∧
  (∀ (M : KhMatching) (res : Bool), IsBipartiteMatching B col M →
    let sm := khSmoothCrossing B M c res
    let μ := chdMatchAdj B M res
    let τ := chdClosePartner B c sm
    let step := fun nd => τ (μ nd)
    let R_sm (u v : Fin nNodes) : Prop :=
      μ u.val = v.val ∨ (u.val, v.val) ∈ glues ∨ (v.val, u.val) ∈ glues
    sm.bNew = bNew ∧
    sm.glues = glues ∧
    sm.openPairs = openPairs ∧
    IsBipartiteMatching bNew col' sm.mNew ∧
    (∀ nd < nNodes, μ nd < nNodes ∧ μ (μ nd) = nd ∧ μ nd ≠ nd ∧
      chdNodeCol B col s (μ nd) = !chdNodeCol B col s nd) ∧
    (∀ nd < kB, μ nd < kB ∧ B.getD (μ nd) 0 = khPartner M (B.getD nd 0)) ∧
    (∀ j < 4, μ (kB + j) = kB +
      (if res then match j with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
       else match j with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2)) ∧
    (∀ nd < nNodes, τ nd < nNodes ∧ τ (τ nd) = nd ∧ τ nd ≠ nd ∧
      chdNodeCol B col s (τ nd) = !chdNodeCol B col s nd) ∧
    (∀ i < sm.loops.length,
      sm.loops.getD i [] ≠ [] ∧
      List.Pairwise (· < ·) (sm.loops.getD i []) ∧
      (∀ x ∈ sm.loops.getD i [], x < nNodes ∧ x ∉ openNds) ∧
      (∃ x ∈ sm.loops.getD i [], chdNodeCol B col s x = true)) ∧
    (∀ i < sm.loops.length, ∀ j < sm.loops.length, ∀ x,
      x ∈ sm.loops.getD i [] → x ∈ sm.loops.getD j [] → i = j) ∧
    (∀ i < sm.loops.length, ∀ u : Fin nNodes, u.val ∈ sm.loops.getD i [] →
      ∀ v : Fin nNodes, (v.val ∈ sm.loops.getD i [] ↔ Relation.EqvGen R_sm u v)) ∧
    (∀ u : Fin nNodes,
      (∃ i < sm.loops.length, u.val ∈ sm.loops.getD i []) ↔
        ¬ (∃ lbl ∈ bNew, ∃ h : ndOfLbl lbl < nNodes, Relation.EqvGen R_sm u ⟨ndOfLbl lbl, h⟩)) ∧
    (∀ lbl ∈ bNew, ∀ lbl' ∈ bNew, ∀ (h₁ : ndOfLbl lbl < nNodes) (h₂ : ndOfLbl lbl' < nNodes),
      Relation.EqvGen R_sm ⟨ndOfLbl lbl, h₁⟩ ⟨ndOfLbl lbl', h₂⟩ ↔
        lbl' = lbl ∨ lbl' = khPartner sm.mNew lbl) ∧
    (∀ i < sm.loops.length, ∀ u < nNodes, ∀ v < nNodes,
      chdNodeCol B col s u = true → chdNodeCol B col s v = true →
      u ∈ sm.loops.getD i [] →
      ((∃ t : ℕ, (step^[t]) u = v) ↔ v ∈ sm.loops.getD i [])) ∧
    (∀ lbl ∈ bNew, col' lbl = true →
      ∃ L : ℕ,
        (∀ t ≤ L, μ ((step^[t]) (ndOfLbl lbl)) ∈ openNds ↔ t = L) ∧
        μ ((step^[L]) (ndOfLbl lbl)) = ndOfLbl (khPartner sm.mNew lbl) ∧
        (step^[L + 1]) (ndOfLbl lbl) = ndOfLbl lbl ∧
        (∀ (h₀ : ndOfLbl lbl < nNodes) (v : Fin nNodes),
          chdNodeCol B col s v.val = true →
          (Relation.EqvGen R_sm ⟨ndOfLbl lbl, h₀⟩ v ↔ ∃ t ≤ L, (step^[t]) (ndOfLbl lbl) = v.val))))


def ChdHorizPolarSpec (B : List ℕ) (col : ℕ → Bool) (c : Crossing) (s : Bool) : Prop :=
  let kB := B.length
  let nNodes := kB + 4
  let glues := (chdCrossingPorts B c).1
  let openPairs := (chdCrossingPorts B c).2
  let openNds := openPairs.map Prod.snd
  (∀ (M0 M1 : KhMatching) (res : Bool),
    IsBipartiteMatching B col M0 → IsBipartiteMatching B col M1 →
    let sm0 := khSmoothCrossing B M0 c res
    let sm1 := khSmoothCrossing B M1 c res
    let c01 := khCyclesOfMatchings M0 M1
    let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
    let μ₀ := chdMatchAdj B M0 res
    let μ₁ := chdMatchAdj B M1 res
    (∀ (mF : ℕ) (qd : ℕ × ℕ × ℕ × ℕ),
      qd ∈ khHorizDeloopAllBits B c01 cOut sm0 sm1 mF res res →
      qd.1 < (1 <<< sm0.loops.length) ∧
      qd.2.1 < (1 <<< sm1.loops.length) ∧
      qd.2.2.1 < (1 <<< cOut.length) ∧
      1 ≤ qd.2.2.2) ∧
    ∃ (S : PolarSurface (Fin c01.length ⊕ (Fin sm0.loops.length ⊕ (Fin sm1.loops.length ⊕ Fin cOut.length))))
      (ptComp : Fin nNodes → Fin S.nComps),
      Function.Surjective ptComp ∧
      S.pol = Sum.elim (fun _ => false)
        (Sum.elim (fun _ => true) (Sum.elim (fun _ => false) (fun _ => true))) ∧
      (∀ r : Fin S.nComps, S.d r = 0) ∧
      (∀ u v : Fin nNodes, ptComp u = ptComp v ↔
        Relation.EqvGen (fun x y : Fin nNodes =>
          μ₀ x.val = y.val ∨ μ₁ x.val = y.val ∨
          (x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues) u v) ∧
      (∀ (i : Fin c01.length) (nd : Fin nNodes),
        nd.val < kB → B.getD nd.val 0 ∈ c01.getD i.val [] → S.compOf (Sum.inl i) = ptComp nd) ∧
      (∀ (i : Fin sm0.loops.length) (nd : Fin nNodes),
        nd.val ∈ sm0.loops.getD i.val [] → S.compOf (Sum.inr (Sum.inl i)) = ptComp nd) ∧
      (∀ (j : Fin sm1.loops.length) (nd : Fin nNodes),
        nd.val ∈ sm1.loops.getD j.val [] → S.compOf (Sum.inr (Sum.inr (Sum.inl j))) = ptComp nd) ∧
      (∀ (k : Fin cOut.length) (lbl : ℕ) (nd : Fin nNodes),
        lbl ∈ cOut.getD k.val [] → (lbl, nd.val) ∈ openPairs →
        S.compOf (Sum.inr (Sum.inr (Sum.inr k))) = ptComp nd) ∧
      (∀ r : Fin S.nComps, polarChiPunc S r =
        ((Finset.univ.filter (fun nd : Fin nNodes =>
          nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = r)).card : ℤ) -
        ((Finset.univ.filter (fun nd : Fin nNodes =>
          nd.val < kB ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = r)).card : ℤ)) ∧
      (∀ (mF b0 b1 outM : ℕ),
        b0 < (1 <<< sm0.loops.length) →
        b1 < (1 <<< sm1.loops.length) →
        outM < (1 <<< cOut.length) →
        (((khHorizDeloopAllBits B c01 cOut sm0 sm1 mF res res).filter (fun qd =>
          Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
          (fun qd => (qd.2.2.2 : ℚ))).sum =
          evalPolarSurface S
            (Sum.elim (maskBits mF) (Sum.elim (maskBits b0) (Sum.elim (maskBits b1) (maskBits outM)))))) ∧
  (∀ (M : KhMatching), IsBipartiteMatching B col M →
    let sm0 := khSmoothCrossing B M c false
    let sm1 := khSmoothCrossing B M c true
    let c01 := khCyclesOfMatchings M M
    let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
    let μ₀ := chdMatchAdj B M false
    let μ₁ := chdMatchAdj B M true
    (∀ qd : ℕ × ℕ × ℕ × ℕ,
      qd ∈ khHorizDeloopAllBits B c01 cOut sm0 sm1 0 false true →
      qd.1 < (1 <<< sm0.loops.length) ∧
      qd.2.1 < (1 <<< sm1.loops.length) ∧
      qd.2.2.1 < (1 <<< cOut.length) ∧
      1 ≤ qd.2.2.2) ∧
    ∃ (S : PolarSurface (Fin sm0.loops.length ⊕ (Fin sm1.loops.length ⊕ Fin cOut.length)))
      (ptComp : Fin nNodes → Fin S.nComps),
      Function.Surjective ptComp ∧
      S.pol = Sum.elim (fun _ => true) (Sum.elim (fun _ => false) (fun _ => true)) ∧
      (∀ r : Fin S.nComps, S.d r = 0) ∧
      (∀ u v : Fin nNodes, ptComp u = ptComp v ↔
        Relation.EqvGen (fun x y : Fin nNodes =>
          μ₀ x.val = y.val ∨ μ₁ x.val = y.val ∨
          (x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues) u v) ∧
      (∀ (i : Fin sm0.loops.length) (nd : Fin nNodes),
        nd.val ∈ sm0.loops.getD i.val [] → S.compOf (Sum.inl i) = ptComp nd) ∧
      (∀ (j : Fin sm1.loops.length) (nd : Fin nNodes),
        nd.val ∈ sm1.loops.getD j.val [] → S.compOf (Sum.inr (Sum.inl j)) = ptComp nd) ∧
      (∀ (k : Fin cOut.length) (lbl : ℕ) (nd : Fin nNodes),
        lbl ∈ cOut.getD k.val [] → (lbl, nd.val) ∈ openPairs →
        S.compOf (Sum.inr (Sum.inr k)) = ptComp nd) ∧
      (∀ r : Fin S.nComps, polarChiPunc S r =
        ((Finset.univ.filter (fun nd : Fin nNodes =>
          nd.val ∈ openNds ∧ chdNodeCol B col s nd.val = true ∧ ptComp nd = r)).card : ℤ) -
        (if ptComp ⟨kB, Nat.lt_add_of_pos_right (by decide)⟩ = r then 1 else 0)) ∧
      (∀ (b0 b1 outM : ℕ),
        b0 < (1 <<< sm0.loops.length) →
        b1 < (1 <<< sm1.loops.length) →
        outM < (1 <<< cOut.length) →
        (((khHorizDeloopAllBits B c01 cOut sm0 sm1 0 false true).filter (fun qd =>
          Nat.beq qd.1 b0 && Nat.beq qd.2.1 b1 && Nat.beq qd.2.2.1 outM)).map
          (fun qd => (qd.2.2.2 : ℚ))).sum =
          evalPolarSurface S
            (Sum.elim (maskBits b0) (Sum.elim (maskBits b1) (maskBits outM)))))

def chdPsNodeDisk (B : List ℕ) (c01 : List (List ℕ)) (res0 res1 : Bool) (nd : ℕ) : ℕ :=
  let kB := B.length
  let nF := c01.length
  if Nat.blt nd kB then
    khCycleIdxOfPt c01 (B.getD nd 0)
  else
    let j := nd - kB
    if !res0 && !res1 then (if Nat.blt j 2 then nF else nF + 1)
    else if res0 && res1 then (if Nat.beq j 0 || Nat.beq j 3 then nF else nF + 1)
    else nF


def chdPsUfVRoot (B : List ℕ) (c01 : List (List ℕ)) (sm0 sm1 : KhSmoothData)
    (res0 res1 : Bool) : List ℕ :=
  let nF := c01.length
  let xCnt := if Bool.beq res0 res1 then 2 else 1
  let nL0 := sm0.loops.length
  let nL1 := sm1.loops.length
  let nVerts := nF + xCnt + nL0 + nL1
  let nodeDisk := chdPsNodeDisk B c01 res0 res1
  let par0 := List.range nVerts
  let par1 := sm0.glues.foldl (fun p (n1, n2) => khUfUnion p (nodeDisk n1) (nodeDisk n2)) par0
  let par2 := (List.range nL0).foldl (fun p i =>
    (sm0.loops.getD i []).foldl (fun p' nd => khUfUnion p' (nF + xCnt + i) (nodeDisk nd)) p) par1
  let par3 := (List.range nL1).foldl (fun p i =>
    (sm1.loops.getD i []).foldl (fun p' nd => khUfUnion p' (nF + xCnt + nL0 + i) (nodeDisk nd)) p) par2
  (List.range nVerts).map (fun v => khUfFindAux par3 nVerts v)


def chdPsHorizFold (nF xCnt nL0 nL1 : ℕ)
    (vRoot roots edges outRoots : List ℕ) (maskF : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) :=
  let nVerts := nF + xCnt + nL0 + nL1
  roots.foldl (fun acc r =>
    if acc.isEmpty then []
    else
      let vVerts := (List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)
      let vCnt := vVerts.length
      let baseDots := khSumNatList ((List.range nF).filterMap (fun i =>
        if Nat.beq (vRoot.getD i 0) r && khTestBit maskF i then some 1 else none))
      let eCnt := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
      let outIdxs := (List.range outRoots.length).filter (fun idx =>
        Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)
      let kOut := outIdxs.length
      if Nat.blt (2 + eCnt) (kOut + vCnt) then []
      else
        let twoG := (2 + eCnt) - (kOut + vCnt)
        if !Nat.beq (twoG &&& 1) 0 then []
        else
          let g := twoG >>> 1
          let d0 := baseDots + g
          let wt := 1 <<< g
          let caps := (List.range nL0).filter (fun i => Nat.beq (vRoot.getD (nF + xCnt + i) 0) r)
          let cups := (List.range nL1).filter (fun i => Nat.beq (vRoot.getD (nF + xCnt + nL0 + i) 0) r)
          let allCaps1 := khSumNatList (caps.map (fun i => 1 <<< i))
          let extraOpts : List (ℕ × ℕ × ℕ) :=
            [(0, allCaps1, 0)] ++
            caps.map (fun i => (1, allCaps1 - (1 <<< i), 0)) ++
            cups.map (fun j => (1, allCaps1, 1 <<< j))
          let compChoices : List (ℕ × ℕ × ℕ × ℕ) :=
            extraOpts.flatMap (fun (exD, b0M, b1M) =>
              let totD := d0 + exD
              if Nat.beq kOut 0 then
                if Nat.beq totD 1 then [(b0M, b1M, 0, wt)] else []
              else if Nat.ble 2 totD then []
              else
                let allOut1 := khSumNatList (outIdxs.map (fun idx => 1 <<< idx))
                if Nat.beq totD 1 then [(b0M, b1M, allOut1, wt)]
                else outIdxs.map (fun idx => (b0M, b1M, allOut1 - (1 <<< idx), wt)))
          if compChoices.isEmpty then []
          else
            acc.flatMap (fun (b0A, b1A, mA, wA) =>
              compChoices.map (fun (b0C, b1C, mC, wC) =>
                (b0A + b0C, b1A + b1C, mA + mC, wA * wC)))) [(0, 0, 0, 1)]


def ChdPsUfWitness (B : List ℕ) (col : ℕ → Bool) (c : Crossing) (s : Bool)
    (M0 M1 : KhMatching) (res0 res1 : Bool)
    (ptComp : Fin (B.length + 4) →
      Fin (((List.range ((khCyclesOfMatchings M0 M1).length +
        (if Bool.beq res0 res1 then 2 else 1) +
        (khSmoothCrossing B M0 c res0).loops.length +
        (khSmoothCrossing B M1 c res1).loops.length)).filter (fun r =>
          Nat.beq ((chdPsUfVRoot B (khCyclesOfMatchings M0 M1)
            (khSmoothCrossing B M0 c res0) (khSmoothCrossing B M1 c res1) res0 res1).getD r r) r)).length))
    (vComp : ℕ →
      Fin (((List.range ((khCyclesOfMatchings M0 M1).length +
        (if Bool.beq res0 res1 then 2 else 1) +
        (khSmoothCrossing B M0 c res0).loops.length +
        (khSmoothCrossing B M1 c res1).loops.length)).filter (fun r =>
          Nat.beq ((chdPsUfVRoot B (khCyclesOfMatchings M0 M1)
            (khSmoothCrossing B M0 c res0) (khSmoothCrossing B M1 c res1) res0 res1).getD r r) r)).length)) : Prop :=
  let kB := B.length
  let nNodes := kB + 4
  let glues := (chdCrossingPorts B c).1
  let openPairs := (chdCrossingPorts B c).2
  let sm0 := khSmoothCrossing B M0 c res0
  let sm1 := khSmoothCrossing B M1 c res1
  let c01 := khCyclesOfMatchings M0 M1
  let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
  let nF := c01.length
  let xCnt := if Bool.beq res0 res1 then 2 else 1
  let nL0 := sm0.loops.length
  let nL1 := sm1.loops.length
  let nVerts := nF + xCnt + nL0 + nL1
  let nodeDisk := chdPsNodeDisk B c01 res0 res1
  let vRoot := chdPsUfVRoot B c01 sm0 sm1 res0 res1
  let roots := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
  let ndOfLblSm0 (lbl : ℕ) : ℕ :=
    ((sm0.openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0
  let outRoots := cOut.map (fun cyc => nodeDisk (ndOfLblSm0 (cyc.headD 0)))
  let μ₀ := chdMatchAdj B M0 res0
  let μ₁ := chdMatchAdj B M1 res1
  roots.Nodup ∧
  (∀ nd < nNodes,
    nodeDisk nd < nF + xCnt ∧
    nodeDisk (μ₀ nd) = nodeDisk nd ∧
    nodeDisk (μ₁ nd) = nodeDisk nd ∧
    (nd < kB → nodeDisk nd < nF) ∧
    (kB ≤ nd → nF ≤ nodeDisk nd)) ∧
  (∀ v < nF + xCnt, ∃ nd : Fin nNodes,
    chdNodeCol B col s nd.val = true ∧ nodeDisk nd.val = v) ∧
  (res0 = res1 →
    ∀ u₁ u₂ : Fin nNodes, kB ≤ u₁.val → kB ≤ u₂.val →
      chdNodeCol B col s u₁.val = true → chdNodeCol B col s u₂.val = true →
      nodeDisk u₁.val = nodeDisk u₂.val → u₁ = u₂) ∧
  (res0 = false → res1 = true → ∀ j < 4, nodeDisk (kB + j) = nF) ∧
  (∀ k < cOut.length, outRoots.getD k 0 < nF + xCnt) ∧
  Function.Surjective ptComp ∧
  (∀ v < nVerts, ∀ rIdx : Fin roots.length,
    (vComp v = rIdx ↔ Nat.beq (vRoot.getD v 0) (roots[rIdx.val]'rIdx.isLt) = true)) ∧
  (∀ nd : Fin nNodes, vComp (nodeDisk nd.val) = ptComp nd) ∧
  (∀ u v : Fin nNodes, ptComp u = ptComp v ↔
    Relation.EqvGen (fun x y : Fin nNodes =>
      μ₀ x.val = y.val ∨ μ₁ x.val = y.val ∨
      (x.val, y.val) ∈ glues ∨ (y.val, x.val) ∈ glues) u v) ∧
  (∀ (i : Fin nF) (nd : Fin nNodes),
    nd.val < kB → B.getD nd.val 0 ∈ c01.getD i.val [] → vComp i.val = ptComp nd) ∧
  (∀ (i : Fin nL0) (nd : Fin nNodes),
    nd.val ∈ sm0.loops.getD i.val [] → vComp (nF + xCnt + i.val) = ptComp nd) ∧
  (∀ (j : Fin nL1) (nd : Fin nNodes),
    nd.val ∈ sm1.loops.getD j.val [] → vComp (nF + xCnt + nL0 + j.val) = ptComp nd) ∧
  (∀ (k : Fin cOut.length) (lbl : ℕ) (nd : Fin nNodes),
    lbl ∈ cOut.getD k.val [] → (lbl, nd.val) ∈ openPairs →
    vComp (outRoots.getD k.val 0) = ptComp nd)

def khmsAllMatchings (T : KhTangleComplex) : List KhMatching :=
  T.degs.foldl (fun ms d =>
    d.objs.foldl (fun ms' (M, _) =>
      if ms'.any (khMatchingEq M) then ms' else ms' ++ [M]) ms) []


def khmsMIdxOf (allMatchings : List KhMatching) (M : KhMatching) : ℕ :=
  ((List.range allMatchings.length).find? (fun i => khMatchingEq (allMatchings.getD i []) M)).getD 0


def khmsSmTable (T : KhTangleComplex) (c : Crossing) : KhNatTrie KhSmoothData :=
  let bPrev := T.frontier
  let allMatchings := khmsAllMatchings T
  (List.range allMatchings.length).foldl (fun tr i =>
    let M := allMatchings.getD i []
    let tr0 := khTrieSet tr (i <<< 1) (some (khSmoothCrossing bPrev M c false))
    khTrieSet tr0 ((i <<< 1) + 1) (some (khSmoothCrossing bPrev M c true))) .empty


def khmsGetSm (T : KhTangleComplex) (c : Crossing) (mid : ℕ) (res : Bool) : KhSmoothData :=
  (khTrieGet (khmsSmTable T c) ((mid <<< 1) + (if res then 1 else 0))).getD
    { bNew := [], mNew := [], loops := [], glues := [], openPairs := [] }


def khmsStepObjDeg (T : KhTangleComplex) (c : Crossing) (h0 q0 h1 q1 : ℤ)
    (st : List (ℤ × (ℕ × List (KhMatching × ℤ))) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie ℕ))) ×
      KhNatTrie (KhNatTrie ℕ))
    (d : KhTangleDeg) :
    List (ℤ × (ℕ × List (KhMatching × ℤ))) ×
    KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie ℕ))) ×
    KhNatTrie (KhNatTrie ℕ) :=
  let (nMap, iTr, mTr) := st
  let h := d.h
  let hEnc := khEncodeInt h
  let allMatchings := khmsAllMatchings T
  (List.range d.objs.length).foldl (fun (nM, iT, mT) idx =>
    let (M, q) := d.objs.getD idx ([], 0)
    let mid := khmsMIdxOf allMatchings M
    let mT' := khTrieSet2 mT hEnc idx (some mid)
    [(false, h0, q0), (true, h1, q1)].foldl (fun (nM2, iT2, mT2) (res, dh, dq) =>
      let nh := h + dh
      let sm := khmsGetSm T c mid res
      let lCnt := sm.loops.length
      let resKey := if res then 1 else 0
      (List.range (1 <<< lCnt)).foldl (fun (nM3, iT3, mT3) bits =>
        let pop := khPopcount bits
        let nq := q + dq + 2 * (pop : ℤ) - (lCnt : ℤ)
        let (curLen, curRev) := (nM3.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD (0, [])
        let nidx := curLen
        let nM4 := (nh, (curLen + 1, (sm.mNew, nq) :: curRev)) ::
          nM3.filter (fun p => !khIntEq p.1 nh)
        let iT4 := khTrieSet4 iT3 hEnc idx resKey bits (some nidx)
        (nM4, iT4, mT3)) (nM2, iT2, mT2)) (nM, iT, mT'))
    (nMap, iTr, mTr)


def khmsAddSingleEdge (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))))
    (nh : ℤ) (ns nt outMask : ℕ) (val : KhFrac) :
    List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) :=
  if khFracIsZero val then acc
  else
    let dTrie := (acc.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD .empty
    let rTrie := (khTrieGet dTrie ns).getD .empty
    let cTrie := (khTrieGet rTrie nt).getD .empty
    let cur := (khTrieGet cTrie outMask).getD khFracZero
    let nv := khFracAdd cur val
    let cTrie' := if khFracIsZero nv then khTrieSet cTrie outMask none else khTrieSet cTrie outMask (some nv)
    let rTrie' := khTrieSet rTrie nt (if khTrieIsEmpty cTrie' then none else some cTrie')
    let dTrie' := khTrieSet dTrie ns (if khTrieIsEmpty rTrie' then none else some rTrie')
    (nh, dTrie') :: acc.filter (fun p => !khIntEq p.1 nh)


def khmsGetDTrie (acc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac)))) (nh : ℤ) :
    KhNatTrie (KhNatTrie (KhNatTrie KhFrac)) :=
  (acc.find? (fun p => khIntEq p.1 nh)).map Prod.snd |>.getD .empty


def khmsStepDiff1Deg (T : KhTangleComplex) (c : Crossing) (h0 h1 : ℤ)
    (getObjMid : ℤ → ℕ → ℕ) (findNewIdx : ℤ → ℕ → Bool → ℕ → Option ℕ)
    (st : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) ×
      KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ × ℕ))))))
    (d : KhTangleDeg) :
    List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) ×
    KhNatTrie (KhNatTrie (KhNatTrie (KhNatTrie (List (ℕ × ℕ × ℕ × ℕ))))) :=
  let (acc, hdCache) := st
  let h := d.h
  let bPrev := T.frontier
  let allMatchings := khmsAllMatchings T
  d.diff.foldl (fun (acc2, hdC2) ((sIdx, tIdx), (lc : KhCobLinComb)) =>
    let mid0 := getObjMid h sIdx
    let mid1 := getObjMid (h + 1) tIdx
    let M0 := allMatchings.getD mid0 []
    let M1 := allMatchings.getD mid1 []
    [(false, h0), (true, h1)].foldl (fun (acc3, hdC3) (res, dh) =>
      let nh0 := h + dh
      let resKey := if res then 1 else 0
      let sm0 := khmsGetSm T c mid0 res
      let sm1 := khmsGetSm T c mid1 res
      lc.foldl (fun (acc4, hdC4) (mF, coeff) =>
        let (quads, hdC5) := match khTrieGet4 hdC4 mid0 mid1 resKey mF with
          | some qds => (qds, hdC4)
          | none =>
              let c01 := khCyclesOfMatchings M0 M1
              let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
              let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 mF res res
              (qds, khTrieSet4 hdC4 mid0 mid1 resKey mF (some qds))
        let acc5 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
          match findNewIdx h sIdx res b0, findNewIdx (h + 1) tIdx res b1 with
          | some ns, some nt =>
              khmsAddSingleEdge accQ nh0 ns nt outM (khFracMul coeff (true, wt, 1))
          | _, _ => accQ) acc4
        (acc5, hdC5)) (acc3, hdC3)) (acc2, hdC2)) (acc, hdCache)


def khmsStepDiff2Deg (T : KhTangleComplex) (c : Crossing) (h0 : ℤ)
    (getObjMid : ℤ → ℕ → ℕ) (findNewIdx : ℤ → ℕ → Bool → ℕ → Option ℕ)
    (st : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) ×
      KhNatTrie (List (ℕ × ℕ × ℕ × ℕ)))
    (d : KhTangleDeg) :
    List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac))) ×
    KhNatTrie (List (ℕ × ℕ × ℕ × ℕ)) :=
  let (acc, sadCache) := st
  let h := d.h
  let nh0 := h + h0
  let bPrev := T.frontier
  let allMatchings := khmsAllMatchings T
  let sgn : KhFrac := if khIntEven h then khFracOne else khFracNegOne
  (List.range d.objs.length).foldl (fun (acc2, sC2) idx =>
    let mid := getObjMid h idx
    let (quads, sC3) := match khTrieGet sC2 mid with
      | some qds => (qds, sC2)
      | none =>
          let M := allMatchings.getD mid []
          let sm0 := khmsGetSm T c mid false
          let sm1 := khmsGetSm T c mid true
          let c01 := khCyclesOfMatchings M M
          let cOut := khCyclesOfMatchings sm0.mNew sm1.mNew
          let qds := khHorizDeloopAllBits bPrev c01 cOut sm0 sm1 0 false true
          (qds, khTrieSet sC2 mid (some qds))
    let acc3 := quads.foldl (fun accQ (b0, b1, outM, wt) =>
      match findNewIdx h idx false b0, findNewIdx h idx true b1 with
      | some ns, some nt =>
          khmsAddSingleEdge accQ nh0 ns nt outM (khFracMul sgn (true, wt, 1))
      | _, _ => accQ) acc2
    (acc3, sC3)) (acc, sadCache)


def khmsCollectHs (newObjsRevMap : List (ℤ × (ℕ × List (KhMatching × ℤ))))
    (diffAcc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac)))) : List ℤ :=
  (newObjsRevMap.map Prod.fst ++ diffAcc.map Prod.fst).foldl
    (fun hs z => if hs.any (khIntEq z) then hs else hs ++ [z]) []


def khmsOListOf (newObjsRevMap : List (ℤ × (ℕ × List (KhMatching × ℤ)))) (nh : ℤ) :
    List (KhMatching × ℤ) :=
  ((newObjsRevMap.find? (fun p => khIntEq p.1 nh)).map (fun p => p.2.2.reverse)).getD []


def khmsDListOf (diffAcc : List (ℤ × KhNatTrie (KhNatTrie (KhNatTrie KhFrac)))) (nh : ℤ) :
    List ((ℕ × ℕ) × KhCobLinComb) :=
  (khTrieToList (khmsGetDTrie diffAcc nh)).flatMap (fun (ns, rTrie) =>
    (khTrieToList rTrie).filterMap (fun (nt, cTrie) =>
      let lc := khTrieToList cTrie
      if lc.isEmpty then none else some ((ns, nt), lc)))

def khBoolEq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false


def khInsertSortedNatFast (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys =>
      match Nat.ble x y with
      | true => x :: y :: ys
      | false => y :: khInsertSortedNatFast x ys


def khForceListNatSpine : List ℕ → Option (List ℕ)
  | [] => some []
  | a :: as =>
      match khForceListNatSpine as with
      | some as' => some (a :: as')
      | none => none


def sortNatListFastGo : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | y :: ys, acc =>
      let nxt := khInsertSortedNatFast y acc
      match khForceListNatSpine nxt with
      | some nxt' => sortNatListFastGo ys nxt'
      | none => sortNatListFastGo ys nxt


def sortNatListFast (xs : List ℕ) : List ℕ :=
  sortNatListFastGo xs []


def khDedupSortedNatFast : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
      match Nat.beq x y with
      | true => khDedupSortedNatFast (y :: rest)
      | false => x :: khDedupSortedNatFast (y :: rest)


def khInsertPairNatFast (p : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [p]
  | q :: qs =>
      let le :=
        match p, q with
        | (p1, p2), (q1, q2) =>
            match Nat.beq p1 q1 with
            | true => Nat.ble p2 q2
            | false => Nat.ble p1 q1
      match le with
      | true => p :: q :: qs
      | false => q :: khInsertPairNatFast p qs


def khForceListPairSpine : List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | [] => some []
  | a :: as =>
      match khForceListPairSpine as with
      | some as' => some (a :: as')
      | none => none


def khSortPairsNatFastGo : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | q :: qs, acc =>
      let nxt := khInsertPairNatFast q acc
      match khForceListPairSpine nxt with
      | some nxt' => khSortPairsNatFastGo qs nxt'
      | none => khSortPairsNatFastGo qs nxt


def khSortPairsNatFast (ps : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  khSortPairsNatFastGo ps []


def khNatMemFast (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys =>
      match Nat.beq x y with
      | true => true
      | false => khNatMemFast x ys


def khPartnerFast (M : KhMatching) (x : ℕ) : ℕ :=
  match M.find? (fun p => match p with | (u, v) => Nat.beq u x || Nat.beq v x) with
  | some (u, v) => match Nat.beq u x with | true => v | false => u
  | none => x


def khCycleIdxOfPtFast (cycs : List (List ℕ)) (p : ℕ) : ℕ :=
  ((List.range cycs.length).find? (fun i => khNatMemFast p (cycs.getD i []))).getD 0


def khUfFindFast (parent : List ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x =>
      let px := parent.getD x x
      match Nat.beq px x with
      | true => x
      | false => khUfFindFast parent fuel px


def khUfUnionFast (parent : List ℕ) (x y : ℕ) : List ℕ :=
  let n := parent.length
  let rx := khUfFindFast parent n x
  let ry := khUfFindFast parent n y
  match Nat.beq rx ry with
  | true => parent
  | false => parent.set rx ry


def khPopcountAuxFast : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
      match Nat.beq n 0 with
      | true => 0
      | false => Nat.add (Nat.land n 1) (khPopcountAuxFast fuel (Nat.shiftRight n 1))


def khPopcountFast (n : ℕ) : ℕ := khPopcountAuxFast 16 n


def khTestBitFast (m i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1


def khSumNatListFast : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.add x (khSumNatListFast xs)


def khTrieIsNil {α : Type} : KhNatTrie α → Bool
  | .empty => true
  | .node _ _ _ => false


def khTrieGetFast {α : Type} : KhNatTrie α → ℕ → Option α
  | .empty, _ => none
  | .node v l r, k =>
      match Nat.beq k 0 with
      | true => v
      | false =>
          match Nat.beq (Nat.land k 1) 0 with
          | true => khTrieGetFast l (Nat.shiftRight k 1)
          | false => khTrieGetFast r (Nat.shiftRight k 1)


def khTrieGet2Fast {α : Type} (t : KhNatTrie (KhNatTrie α)) (k1 k2 : ℕ) : Option α :=
  match khTrieGetFast t k1 with
  | none => none
  | some t2 => khTrieGetFast t2 k2


def khFoldlOptGo {α β : Type} (rf : α → Option α) (f : α → β → α) : α → List β → α
  | acc, [] => acc
  | acc, x :: xs =>
      match rf (f acc x) with
      | some acc' => khFoldlOptGo rf f acc' xs
      | none => xs.foldl f (f acc x)


def khFoldlOpt {α β : Type} (rf : α → Option α) (f : α → β → α) (init : α) (xs : List β) : α :=
  match xs with
  | [] => match rf init with | some a => a | none => init
  | _ =>
      match rf init with
      | some init' => khFoldlOptGo rf f init' xs
      | none => xs.foldl f init


def khForceOpt {α : Type} (rf : α → Option α) (x : α) : Option α :=
  match rf x with
  | some y => some y
  | none => some x


def khReifyBool : Bool → Option Bool
  | false => some false
  | true => some true


def khEvalNibbleFast (b : ℕ) : ℕ :=
  match Nat.ble 8 b with
  | false =>
      match Nat.ble 4 b with
      | false =>
          match Nat.ble 2 b with
          | false => match Nat.beq b 0 with | true => 0 | false => 1
          | true => match Nat.beq b 2 with | true => 2 | false => 3
      | true =>
          match Nat.ble 6 b with
          | false => match Nat.beq b 4 with | true => 4 | false => 5
          | true => match Nat.beq b 6 with | true => 6 | false => 7
  | true =>
      match Nat.ble 12 b with
      | false =>
          match Nat.ble 10 b with
          | false => match Nat.beq b 8 with | true => 8 | false => 9
          | true => match Nat.beq b 10 with | true => 10 | false => 11
      | true =>
          match Nat.ble 14 b with
          | false => match Nat.beq b 12 with | true => 12 | false => 13
          | true => match Nat.beq b 14 with | true => 14 | false => 15


def khEvalNatHexFast : ℕ → ℕ → Option ℕ
  | 0, n => some n
  | fuel + 1, n =>
      match Nat.ble 16 n with
      | false => some (khEvalNibbleFast n)
      | true =>
          let lo := khEvalNibbleFast (Nat.land n 15)
          match khEvalNatHexFast fuel (Nat.shiftRight n 4) with
          | some hi => some (Nat.lor (Nat.shiftLeft hi 4) lo)
          | none => none


def khReifyNat (n : ℕ) : Option ℕ :=
  match Nat.ble 16 n with
  | false => some (khEvalNibbleFast n)
  | true => khEvalNatHexFast 8 n


def khPingBigNat (n : ℕ) : Option ℕ :=
  match Nat.ble 0 n with
  | true => some n
  | false => none


def khReifyInt : ℤ → Option ℤ
  | Int.ofNat n => match khReifyNat n with | some n' => some (Int.ofNat n') | none => none
  | Int.negSucc n => match khReifyNat n with | some n' => some (Int.negSucc n') | none => none


def khPingBigInt : ℤ → Option ℤ
  | Int.ofNat n => match khPingBigNat n with | some n' => some (Int.ofNat n') | none => none
  | Int.negSucc n => match khPingBigNat n with | some n' => some (Int.negSucc n') | none => none


def khReifyFrac : KhFrac → Option KhFrac
  | (b, n, d) =>
      match khReifyBool b, khReifyNat n, khReifyNat d with
      | some b', some n', some d' => some (b', n', d')
      | _, _, _ => none


def khReifyOpt {α : Type} (rf : α → Option α) : Option α → Option (Option α)
  | none => some none
  | some x => match rf x with | some x' => some (some x') | none => none


def khReifyPair {α : Type} (ra : α → Option α) (rb : β → Option β) : α × β → Option (α × β)
  | (a, b) =>
      match ra a, rb b with
      | some a', some b' => some (a', b')
      | _, _ => none


def khReifyTrie {α : Type} : KhNatTrie α → Option (KhNatTrie α)
  | .empty => some .empty
  | .node v l r => some (.node v l r)


def khReifyHead {α : Type} (ra : α → Option α) : List α → Option (List α)
  | [] => some []
  | x :: xs =>
      match ra x, xs with
      | some x', [] => some [x']
      | some x', y :: ys => some (x' :: y :: ys)
      | none, _ => none


def khReifyRevAux {α : Type} (ra : α → Option α) : List α → List α → Option (List α)
  | [], acc => some acc
  | x :: xs, acc =>
      match ra x with
      | some x' => khReifyRevAux ra xs (x' :: acc)
      | none => none


def khReifyList {α : Type} (ra : α → Option α) (xs : List α) : Option (List α) :=
  match khReifyRevAux ra xs [] with
  | some rev => khReifyRevAux some rev []
  | none => none


def khReifyMatching : KhMatching → Option KhMatching :=
  khReifyList (khReifyPair khReifyNat khReifyNat)


def khReifyLc : KhCobLinComb → Option KhCobLinComb :=
  khReifyList (khReifyPair khReifyNat khReifyFrac)


def khReifySmooth (sm : KhSmoothData) : Option KhSmoothData :=
  match khReifyList khReifyNat sm.bNew,
        khReifyMatching sm.mNew,
        khReifyList (khReifyList khReifyNat) sm.loops,
        khReifyList (khReifyPair khReifyNat khReifyNat) sm.glues,
        khReifyList (khReifyPair khReifyNat khReifyNat) sm.openPairs with
  | some a, some b, some c, some d, some e =>
      some { bNew := a, mNew := b, loops := c, glues := d, openPairs := e }
  | _, _, _, _, _ => none


def khReifyDegShallow (d : KhTangleDeg) : Option KhTangleDeg :=
  match khReifyInt d.h, khReifyList some d.objs, khReifyList some d.diff with
  | some h', some o', some df' => some (KhTangleDeg.mk h' o' df')
  | _, _, _ => none


def khReifyComplexShallow (T : KhTangleComplex) : Option KhTangleComplex :=
  match khReifyList khReifyNat T.frontier, khReifyList khReifyDegShallow T.degs with
  | some f', some d' => some { frontier := f', degs := d' }
  | _, _ => none


def khReifyDegLazy : KhTangleDeg → Option KhTangleDeg
  | KhTangleDeg.mk h objs diff =>
      match khReifyInt h with
      | some h' => some (KhTangleDeg.mk h' objs diff)
      | none => none


def khReifyComplexLazy (T : KhTangleComplex) : Option KhTangleComplex :=
  match khReifyList khReifyNat T.frontier, khReifyList khReifyDegLazy T.degs with
  | some f', some d' => some { frontier := f', degs := d' }
  | _, _ => none


def khForceMkNode {α : Type} (v : Option α) (l r : KhNatTrie α) : Option (KhNatTrie α) :=
  match l, r with
  | .empty, .empty =>
      match v with
      | none => some .empty
      | some x => some (.node (some x) .empty .empty)
  | .empty, .node rv rl rr => some (.node v .empty (.node rv rl rr))
  | .node lv ll lr, .empty => some (.node v (.node lv ll lr) .empty)
  | .node lv ll lr, .node rv rl rr => some (.node v (.node lv ll lr) (.node rv rl rr))


def khStrictSetAux {α : Type} (rf : α → Option α) :
    ℕ → KhNatTrie α → ℕ → Option α → Option (KhNatTrie α)
  | 0, _, _, _ => none
  | fuel + 1, t, k, val =>
      match t with
      | .empty =>
          match val with
          | none => some .empty
          | some v =>
              match Nat.beq k 0 with
              | true =>
                  match rf v with
                  | some v' => some (.node (some v') .empty .empty)
                  | none => none
              | false =>
                  match Nat.beq (Nat.land k 1) 0 with
                  | true =>
                      match khStrictSetAux rf fuel .empty (Nat.shiftRight k 1) (some v) with
                      | some l' => khForceMkNode none l' .empty
                      | none => none
                  | false =>
                      match khStrictSetAux rf fuel .empty (Nat.shiftRight k 1) (some v) with
                      | some r' => khForceMkNode none .empty r'
                      | none => none
      | .node v l r =>
          match Nat.beq k 0 with
          | true =>
              match val with
              | none => khForceMkNode none l r
              | some x =>
                  match rf x with
                  | some x' => khForceMkNode (some x') l r
                  | none => none
          | false =>
              match Nat.beq (Nat.land k 1) 0 with
              | true =>
                  match khStrictSetAux rf fuel l (Nat.shiftRight k 1) val with
                  | some l' => khForceMkNode v l' r
                  | none => none
              | false =>
                  match khStrictSetAux rf fuel r (Nat.shiftRight k 1) val with
                  | some r' => khForceMkNode v l r'
                  | none => none


def khStrictSetOpt {α : Type} (rf : α → Option α) (t : KhNatTrie α) (k : ℕ) (val : Option α) :
    Option (KhNatTrie α) :=
  match Nat.ble k 1073741823 with
  | true => khStrictSetAux rf 31 t k val
  | false => none


def khStrictSetForceOpt {α : Type} (rf : α → Option α) (t : KhNatTrie α) (k : ℕ) (val : Option α) :
    Option (KhNatTrie α) :=
  match khStrictSetOpt rf t k val with
  | some x => some x
  | none => khReifyTrie (khTrieSet t k val)


def khStrictSet {α : Type} (rf : α → Option α) (t : KhNatTrie α) (k : ℕ) (val : Option α) : KhNatTrie α :=
  match khStrictSetOpt rf t k val with | some x => x | none => khTrieSet t k val


def khStrictSet2Opt {α : Type} (rf : α → Option α) (t : KhNatTrie (KhNatTrie α))
    (k1 k2 : ℕ) (val : Option α) : Option (KhNatTrie (KhNatTrie α)) :=
  let sub := (khTrieGetFast t k1).getD .empty
  match khStrictSetOpt rf sub k2 val with
  | some t2 => khStrictSetOpt khReifyTrie t k1 (match khTrieIsNil t2 with | true => none | false => some t2)
  | none => none


def khStrictSet2ForceOpt {α : Type} (rf : α → Option α) (t : KhNatTrie (KhNatTrie α))
    (k1 k2 : ℕ) (val : Option α) : Option (KhNatTrie (KhNatTrie α)) :=
  match khStrictSet2Opt rf t k1 k2 val with
  | some x => some x
  | none => khReifyTrie (khTrieSet2 t k1 k2 val)


def khStrictSet2 {α : Type} (rf : α → Option α) (t : KhNatTrie (KhNatTrie α))
    (k1 k2 : ℕ) (val : Option α) : KhNatTrie (KhNatTrie α) :=
  match khStrictSet2Opt rf t k1 k2 val with | some x => x | none => khTrieSet2 t k1 k2 val


abbrev KhVec65536 (α : Type) := KhVec16 (KhVec4096 α)


def khReifyVec16 {α : Type} : KhVec16 α → Option (KhVec16 α)
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
      some (.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15)


def khVec16Const {α : Type} (d : α) : KhVec16 α :=
  .mk d d d d d d d d d d d d d d d d


def khVec16Get {α : Type} (v : KhVec16 α) (i : ℕ) : α :=
  match v with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
      match Nat.ble 8 i with
      | false =>
          match Nat.ble 4 i with
          | false =>
              match Nat.ble 2 i with
              | false => match Nat.beq i 0 with | true => a0 | false => a1
              | true => match Nat.beq i 2 with | true => a2 | false => a3
          | true =>
              match Nat.ble 6 i with
              | false => match Nat.beq i 4 with | true => a4 | false => a5
              | true => match Nat.beq i 6 with | true => a6 | false => a7
      | true =>
          match Nat.ble 12 i with
          | false =>
              match Nat.ble 10 i with
              | false => match Nat.beq i 8 with | true => a8 | false => a9
              | true => match Nat.beq i 10 with | true => a10 | false => a11
          | true =>
              match Nat.ble 14 i with
              | false => match Nat.beq i 12 with | true => a12 | false => a13
              | true => match Nat.beq i 14 with | true => a14 | false => a15


def khVec16ModifyOpt {α : Type} (f : α → Option α) (v : KhVec16 α) (i : ℕ) : Option (KhVec16 α) :=
  match v with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
      match Nat.ble 8 i with
      | false =>
          match Nat.ble 4 i with
          | false =>
              match Nat.ble 2 i with
              | false =>
                  match Nat.beq i 0 with
                  | true => match f a0 with | some x => some (.mk x a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) | none => none
                  | false => match f a1 with | some x => some (.mk a0 x a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) | none => none
              | true =>
                  match Nat.beq i 2 with
                  | true => match f a2 with | some x => some (.mk a0 a1 x a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) | none => none
                  | false => match f a3 with | some x => some (.mk a0 a1 a2 x a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) | none => none
          | true =>
              match Nat.ble 6 i with
              | false =>
                  match Nat.beq i 4 with
                  | true => match f a4 with | some x => some (.mk a0 a1 a2 a3 x a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) | none => none
                  | false => match f a5 with | some x => some (.mk a0 a1 a2 a3 a4 x a6 a7 a8 a9 a10 a11 a12 a13 a14 a15) | none => none
              | true =>
                  match Nat.beq i 6 with
                  | true => match f a6 with | some x => some (.mk a0 a1 a2 a3 a4 a5 x a7 a8 a9 a10 a11 a12 a13 a14 a15) | none => none
                  | false => match f a7 with | some x => some (.mk a0 a1 a2 a3 a4 a5 a6 x a8 a9 a10 a11 a12 a13 a14 a15) | none => none
      | true =>
          match Nat.ble 12 i with
          | false =>
              match Nat.ble 10 i with
              | false =>
                  match Nat.beq i 8 with
                  | true => match f a8 with | some x => some (.mk a0 a1 a2 a3 a4 a5 a6 a7 x a9 a10 a11 a12 a13 a14 a15) | none => none
                  | false => match f a9 with | some x => some (.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 x a10 a11 a12 a13 a14 a15) | none => none
              | true =>
                  match Nat.beq i 10 with
                  | true => match f a10 with | some x => some (.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 x a11 a12 a13 a14 a15) | none => none
                  | false => match f a11 with | some x => some (.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 x a12 a13 a14 a15) | none => none
          | true =>
              match Nat.ble 14 i with
              | false =>
                  match Nat.beq i 12 with
                  | true => match f a12 with | some x => some (.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 x a13 a14 a15) | none => none
                  | false => match f a13 with | some x => some (.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 x a14 a15) | none => none
              | true =>
                  match Nat.beq i 14 with
                  | true => match f a14 with | some x => some (.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 x a15) | none => none
                  | false => match f a15 with | some x => some (.mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 x) | none => none


def khVec16SetOpt {α : Type} (rf : α → Option α) (v : KhVec16 α) (i : ℕ) (x : α) : Option (KhVec16 α) :=
  khVec16ModifyOpt (fun _ => khForceOpt rf x) v i


def khVec256Const {α : Type} (d : α) : KhVec256 α :=
  match khReifyVec16 (khVec16Const d) with
  | some v1 => khVec16Const v1
  | none => khVec16Const (khVec16Const d)


def khVec256Get {α : Type} (v : KhVec256 α) (i : ℕ) : α :=
  khVec16Get (khVec16Get v (Nat.shiftRight i 4)) (Nat.land i 15)


def khVec256SetOpt {α : Type} (rf : α → Option α) (v : KhVec256 α) (i : ℕ) (x : α) : Option (KhVec256 α) :=
  khVec16ModifyOpt (fun sub => khVec16SetOpt rf sub (Nat.land i 15) x) v (Nat.shiftRight i 4)


def khVec4096Const {α : Type} (d : α) : KhVec4096 α :=
  match khReifyVec16 (khVec256Const d) with
  | some v2 => khVec16Const v2
  | none => khVec16Const (khVec256Const d)


def khVec4096Get {α : Type} (v : KhVec4096 α) (i : ℕ) : α :=
  khVec256Get (khVec16Get v (Nat.shiftRight i 8)) (Nat.land i 255)


def khVec4096SetOpt {α : Type} (rf : α → Option α) (v : KhVec4096 α) (i : ℕ) (x : α) : Option (KhVec4096 α) :=
  khVec16ModifyOpt (fun sub => khVec256SetOpt rf sub (Nat.land i 255) x) v (Nat.shiftRight i 8)


def khVec65536Const {α : Type} (d : α) : KhVec65536 α :=
  match khReifyVec16 (khVec4096Const d) with
  | some v3 => khVec16Const v3
  | none => khVec16Const (khVec4096Const d)


def khVec65536Get {α : Type} (v : KhVec65536 α) (i : ℕ) : α :=
  khVec4096Get (khVec16Get v (Nat.shiftRight i 12)) (Nat.land i 4095)


def khVec65536SetOpt {α : Type} (rf : α → Option α) (v : KhVec65536 α) (i : ℕ) (x : α) : Option (KhVec65536 α) :=
  khVec16ModifyOpt (fun sub => khVec4096SetOpt rf sub (Nat.land i 4095) x) v (Nat.shiftRight i 12)


def khVec16Set {α : Type} (rf : α → Option α) (v : KhVec16 α) (i : ℕ) (x : α) : KhVec16 α :=
  (khVec16SetOpt rf v i x).getD v


def khVec256Set {α : Type} (rf : α → Option α) (v : KhVec256 α) (i : ℕ) (x : α) : KhVec256 α :=
  (khVec256SetOpt rf v i x).getD v


def khVec4096Set {α : Type} (rf : α → Option α) (v : KhVec4096 α) (i : ℕ) (x : α) : KhVec4096 α :=
  (khVec4096SetOpt rf v i x).getD v


def khVec65536Set {α : Type} (rf : α → Option α) (v : KhVec65536 α) (i : ℕ) (x : α) : KhVec65536 α :=
  (khVec65536SetOpt rf v i x).getD v


def khCtzBin : ℕ → ℕ → ℕ → ℕ
  | 0, _, base => base
  | k + 1, n, base =>
      let sh := Nat.shiftLeft 1 k
      let hi := Nat.shiftRight n sh
      match Nat.beq (Nat.shiftLeft hi sh) n with
      | true => khCtzBin k hi (Nat.add base sh)
      | false => khCtzBin k n base



def khDecodeWordSextets : ℕ → ℕ → ℕ → ℕ → List ℕ → (ℕ × ℕ × List ℕ)
  | 0, _, cur, sh, acc => (cur, sh, acc)
  | k + 1, w, cur, sh, acc =>
      let b := Nat.land w 63
      let w' := Nat.shiftRight w 6
      let cur' := Nat.lor cur (Nat.shiftLeft (Nat.land b 31) sh)
      match Nat.beq (Nat.land b 32) 0 with
      | true =>
          let cOpt :=
            match Nat.ble 65536 cur' with
            | false => khReifyNat cur'
            | true => khPingBigNat cur'
          match cOpt, khPingBigNat w' with
          | some cFin, some wFin => khDecodeWordSextets k wFin 0 0 (cFin :: acc)
          | _, _ => khDecodeWordSextets k w' 0 0 (cur' :: acc)
      | false =>
          let sh' := Nat.add sh 5
          match khPingBigNat cur', khReifyNat sh', khPingBigNat w' with
          | some cMid, some sMid, some wFin => khDecodeWordSextets k wFin cMid sMid acc
          | _, _, _ => khDecodeWordSextets k w' cur' sh' acc


def khDecodePackedWordsAux : List ℕ → ℕ → ℕ → List ℕ → List ℕ
  | [], _, _, acc => acc.reverse
  | cnt :: w :: rest, cur, sh, acc =>
      match khDecodeWordSextets cnt w cur sh acc with
      | (cur', sh', acc') => khDecodePackedWordsAux rest cur' sh' acc'
  | [_], _, _, acc => acc.reverse


def khDecodeVarintsWords (ws : List ℕ) : List ℕ :=
  khDecodePackedWordsAux ws 0 0 []


def khDecodePairsAux : ℕ → List ℕ → KhMatching → (KhMatching × List ℕ)
  | 0, rest, acc => (acc.reverse, rest)
  | k + 1, u :: v :: rest, acc => khDecodePairsAux k rest ((u, v) :: acc)
  | _, rest, acc => (acc.reverse, rest)


def khDecodeMsLoop : ℕ → ℕ → List ℕ → KhNatTrie KhMatching → (KhNatTrie KhMatching × List ℕ)
  | 0, _, rest, tbl => (tbl, rest)
  | cnt + 1, idx, k :: rest, tbl =>
      match khDecodePairsAux k rest [] with
      | (M, rest') =>
          match khStrictSetForceOpt khReifyMatching tbl idx (some M), khReifyNat (Nat.add idx 1) with
          | some tbl', some idx' => khDecodeMsLoop cnt idx' rest' tbl'
          | _, _ => khDecodeMsLoop cnt (Nat.add idx 1) rest' (khTrieSet tbl idx (some M))
  | _, _, rest, tbl => (tbl, rest)


def khDecodeLcEntriesAux : ℕ → List ℕ → KhCobLinComb → (KhCobLinComb × List ℕ)
  | 0, rest, acc => (acc.reverse, rest)
  | k + 1, mask :: code :: rest, acc =>
      let pos := Nat.beq (Nat.land code 1) 1
      let dc := Nat.land (Nat.shiftRight code 1) 3
      let den :=
        match Nat.beq dc 0 with
        | true => 1
        | false => match Nat.beq dc 1 with | true => 2 | false => 4
      let num := Nat.shiftRight code 3
      match khReifyFrac (pos, num, den) with
      | some kf => khDecodeLcEntriesAux k rest ((mask, kf) :: acc)
      | none => khDecodeLcEntriesAux k rest ((mask, (pos, num, den)) :: acc)
  | _, rest, acc => (acc.reverse, rest)


def khDecodeLcsLoop : ℕ → ℕ → List ℕ → KhNatTrie KhCobLinComb → (KhNatTrie KhCobLinComb × List ℕ)
  | 0, _, rest, tbl => (tbl, rest)
  | cnt + 1, idx, k :: rest, tbl =>
      match khDecodeLcEntriesAux k rest [] with
      | (lc, rest') =>
          match khStrictSetForceOpt (khReifyHead some) tbl idx (some lc), khReifyNat (Nat.add idx 1) with
          | some tbl', some idx' => khDecodeLcsLoop cnt idx' rest' tbl'
          | _, _ => khDecodeLcsLoop cnt (Nat.add idx 1) rest' (khTrieSet tbl idx (some lc))
  | _, _, rest, tbl => (tbl, rest)


def khDecodeObjsAux (msTbl : KhNatTrie KhMatching) :
    ℕ → List ℕ → List (KhMatching × ℤ) → (List (KhMatching × ℤ) × List ℕ)
  | 0, rest, acc => (acc.reverse, rest)
  | k + 1, mid :: qCode :: rest, acc =>
      let q : ℤ := Int.sub (Int.ofNat qCode) 64
      match khTrieGetFast msTbl mid, khReifyInt q with
      | some M, some q' => khDecodeObjsAux msTbl k rest ((M, q') :: acc)
      | mOpt, _ => khDecodeObjsAux msTbl k rest ((mOpt.getD [], q) :: acc)
  | _, rest, acc => (acc.reverse, rest)


def khDecodeRunTargetsAux (lcTbl : KhNatTrie KhCobLinComb) (ns : ℕ) :
    ℕ → List ℕ → List ((ℕ × ℕ) × KhCobLinComb) → (List ((ℕ × ℕ) × KhCobLinComb) × List ℕ)
  | 0, rest, acc => (acc, rest)
  | k + 1, nt :: lcId :: rest, acc =>
      match khTrieGetFast lcTbl lcId with
      | some lc => khDecodeRunTargetsAux lcTbl ns k rest (((ns, nt), lc) :: acc)
      | none => khDecodeRunTargetsAux lcTbl ns k rest (((ns, nt), []) :: acc)
  | _, rest, acc => (acc, rest)


def khDecodeRunsAux (lcTbl : KhNatTrie KhCobLinComb) :
    ℕ → List ℕ → List ((ℕ × ℕ) × KhCobLinComb) → (List ((ℕ × ℕ) × KhCobLinComb) × List ℕ)
  | 0, rest, acc => (acc.reverse, rest)
  | k + 1, ns :: rlen :: rest, acc =>
      match khDecodeRunTargetsAux lcTbl ns rlen rest acc with
      | (acc', rest') => khDecodeRunsAux lcTbl k rest' acc'
  | _, rest, acc => (acc.reverse, rest)


def khDecodeDegsLoop (msTbl : KhNatTrie KhMatching) (lcTbl : KhNatTrie KhCobLinComb) :
    ℕ → List ℕ → List KhTangleDeg → List KhTangleDeg
  | 0, _, acc => acc.reverse
  | cnt + 1, hCode :: nObjs :: rest, acc =>
      let hRaw : ℤ := Int.sub (Int.ofNat hCode) 64
      match khReifyInt hRaw, khDecodeObjsAux msTbl nObjs rest [] with
      | some h, (objs, rest1) =>
          match rest1 with
          | [] => (KhTangleDeg.mk h objs [] :: acc).reverse
          | nRuns :: rest2 =>
              match khDecodeRunsAux lcTbl nRuns rest2 [] with
              | (diff, rest3) =>
                  match khReifyDegShallow (KhTangleDeg.mk h objs diff) with
                  | some d' => khDecodeDegsLoop msTbl lcTbl cnt rest3 (d' :: acc)
                  | none => khDecodeDegsLoop msTbl lcTbl cnt rest3 (KhTangleDeg.mk h objs diff :: acc)
      | none, (objs, _) => (KhTangleDeg.mk hRaw objs [] :: acc).reverse
  | _, _, acc => acc.reverse


def khDecodeComplexWords (ws : List ℕ) : KhTangleComplex :=
  match khDecodeVarintsWords ws with
  | [] => khEmptyTangle
  | nB :: rest0 =>
      match khReifyList khReifyNat (rest0.take nB) with
      | none => khEmptyTangle
      | some B =>
          match rest0.drop nB with
          | [] => { frontier := B, degs := [] }
          | nMs :: rest1 =>
              match khDecodeMsLoop nMs 0 rest1 .empty with
              | (msTbl, rest2) =>
                  match rest2 with
                  | [] => { frontier := B, degs := [] }
                  | nLcs :: rest3 =>
                      match khDecodeLcsLoop nLcs 0 rest3 .empty with
                      | (lcTbl, rest4) =>
                          match rest4 with
                          | [] => { frontier := B, degs := [] }
                          | nDegs :: rest5 =>
                              { frontier := B, degs := khDecodeDegsLoop msTbl lcTbl nDegs rest5 [] }


def khDecodeDictWords (dictWords : List ℕ) : KhNatTrie KhMatching × KhNatTrie KhCobLinComb :=
  match khDecodeVarintsWords dictWords with
  | nMs :: rest1 =>
      match khDecodeMsLoop nMs 0 rest1 .empty with
      | (msTbl, nLcs :: rest3) =>
          match khDecodeLcsLoop nLcs 0 rest3 .empty with
          | (lcTbl, _) => (msTbl, lcTbl)
      | (msTbl, []) => (msTbl, .empty)
  | [] => (.empty, .empty)


def khDecodeObjsWords (msTbl : KhNatTrie KhMatching) (oWords : List ℕ) : List (KhMatching × ℤ) :=
  match khDecodeVarintsWords oWords with
  | nObjs :: rest =>
      match khDecodeObjsAux msTbl nObjs rest [] with
      | (objs, _) => objs
  | [] => []


def khDecodeDiffWords (lcTbl : KhNatTrie KhCobLinComb) (dWords : List ℕ) : List ((ℕ × ℕ) × KhCobLinComb) :=
  match khDecodeVarintsWords dWords with
  | nRuns :: rest =>
      match khDecodeRunsAux lcTbl nRuns rest [] with
      | (diff, _) => diff
  | [] => []


def khDecodeLazyComplex (spec : List ℕ × List ℕ × List (ℤ × List ℕ × List ℕ)) : KhTangleComplex :=
  match spec with
  | (B, dictWords, degSpecs) =>
      match khDecodeDictWords dictWords with
      | (msTbl, lcTbl) =>
          let degs := degSpecs.map (fun ds =>
            match ds with
            | (h, oWords, dWords) =>
                KhTangleDeg.mk h (khDecodeObjsWords msTbl oWords) (khDecodeDiffWords lcTbl dWords))
          { frontier := B, degs := degs }


def khDecodeWavefrontWords (ws : List ℕ) : List ((ℕ × ℕ) × KhCobLinComb) × List (KhMatching × ℤ) :=
  match khDecodeVarintsWords ws with
  | nMs :: rest1 =>
      match khDecodeMsLoop nMs 0 rest1 .empty with
      | (msTbl, nLcs :: rest2) =>
          match khDecodeLcsLoop nLcs 0 rest2 .empty with
          | (lcTbl, nObjs :: rest3) =>
              match khDecodeObjsAux msTbl nObjs rest3 [] with
              | (currObjs, nRuns :: rest4) =>
                  match khDecodeRunsAux lcTbl nRuns rest4 [] with
                  | (prevDiff, _) => (prevDiff, currObjs)
              | (currObjs, []) => ([], currObjs)
          | _ => ([], [])
      | _ => ([], [])
  | [] => ([], [])



def khNatListEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && khNatListEq xs ys
  | _, _ => false


def khFracEqBool : KhFrac → KhFrac → Bool
  | (p1, n1, d1), (p2, n2, d2) =>
      khBoolEq p1 p2 && Nat.beq n1 n2 && Nat.beq d1 d2


def khLcEqBool : KhCobLinComb → KhCobLinComb → Bool
  | [], [] => true
  | (m1, f1) :: xs, (m2, f2) :: ys =>
      Nat.beq m1 m2 && khFracEqBool f1 f2 && khLcEqBool xs ys
  | _, _ => false


def khObjsEqBool : List (KhMatching × ℤ) → List (KhMatching × ℤ) → Bool
  | [], [] => true
  | (m1, q1) :: xs, (m2, q2) :: ys =>
      khMatchingEq m1 m2 && khIntEq q1 q2 && khObjsEqBool xs ys
  | _, _ => false


def khDiffEqBool : List ((ℕ × ℕ) × KhCobLinComb) → List ((ℕ × ℕ) × KhCobLinComb) → Bool
  | [], [] => true
  | ((s1, t1), lc1) :: xs, ((s2, t2), lc2) :: ys =>
      Nat.beq s1 s2 && Nat.beq t1 t2 && khLcEqBool lc1 lc2 && khDiffEqBool xs ys
  | _, _ => false


def khDegsEqBool : List KhTangleDeg → List KhTangleDeg → Bool
  | [], [] => true
  | d1 :: xs, d2 :: ys =>
      khIntEq d1.h d2.h && khObjsEqBool d1.objs d2.objs && khDiffEqBool d1.diff d2.diff &&
      khDegsEqBool xs ys
  | _, _ => false


def khComplexEqBool (T₁ T₂ : KhTangleComplex) : Bool :=
  khNatListEq T₁.frontier T₂.frontier && khDegsEqBool T₁.degs T₂.degs


def khZeroLc64 : ℕ :=
  khFoldlOpt khPingBigNat (fun acc m =>
    Nat.lor acc (Nat.shiftLeft 32768 (Nat.shiftLeft m 4))) 0 (List.range 64)


def khConst0080_64 : ℕ :=
  khFoldlOpt khPingBigNat (fun acc m =>
    Nat.lor acc (Nat.shiftLeft 128 (Nat.shiftLeft m 4))) 0 (List.range 64)


def khMaskFF00_64 : ℕ :=
  khFoldlOpt khPingBigNat (fun acc m =>
    Nat.lor acc (Nat.shiftLeft 65280 (Nat.shiftLeft m 4))) 0 (List.range 64)


def khCheckLanesIn128 (pk : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.add pk khConst0080_64) khMaskFF00_64) khZeroLc64


def khPackLcQ4Aux : KhCobLinComb → ℕ → Option ℕ
  | [], acc => khPingBigNat acc
  | (m, (pos, n, d)) :: rest, acc =>
      match Nat.ble 64 m || Nat.beq n 0 with
      | true => none
      | false =>
          let okDen :=
            match Nat.beq d 1 with
            | true => true
            | false =>
                match Nat.beq d 2 || Nat.beq d 4 with
                | true => Nat.beq (Nat.land n 1) 1
                | false => false
          match okDen with
          | false => none
          | true =>
              let sc := match Nat.beq d 1 with | true => 4 | false => match Nat.beq d 2 with | true => 2 | false => 1
              let mag := Nat.mul n sc
              let okMag := match pos with | true => Nat.ble mag 127 | false => Nat.ble mag 128
              match okMag with
              | false => none
              | true =>
                  let sh := Nat.shiftLeft m 4
                  match Nat.beq (Nat.land (Nat.shiftRight acc sh) 65535) 32768 with
                  | false => none
                  | true =>
                      let acc' :=
                        match pos with
                        | true => Nat.add acc (Nat.shiftLeft mag sh)
                        | false => Nat.sub acc (Nat.shiftLeft mag sh)
                      match khPingBigNat acc' with
                      | some a' => khPackLcQ4Aux rest a'
                      | none => none


def khPackLcQ4 (lc : KhCobLinComb) : Option ℕ :=
  khPackLcQ4Aux lc khZeroLc64


def khUnpackLcQ4Aux : ℕ → ℕ → ℕ → ℕ → KhNatTrie KhFrac → KhCobLinComb
  | 0, _, _, _, acc => khTrieToList acc
  | fuel + 1, diff, cur, m, acc =>
      match Nat.beq diff 0 with
      | true => khTrieToList acc
      | false =>
          let accOpt : Option (KhNatTrie KhFrac) :=
            match Nat.beq (Nat.land diff 65535) 0 with
            | true => some acc
            | false =>
                let lane := Nat.land cur 65535
                match (match Nat.ble 32768 lane with
                       | true => (true, Nat.sub lane 32768)
                       | false => (false, Nat.sub 32768 lane)) with
                | (pos, mag) =>
                    match Nat.beq mag 0 with
                    | true => some acc
                    | false =>
                        let kf : KhFrac :=
                          match Nat.beq (Nat.land mag 3) 0 with
                          | true => (pos, Nat.shiftRight mag 2, 1)
                          | false =>
                              match Nat.beq (Nat.land mag 1) 0 with
                              | true => (pos, Nat.shiftRight mag 1, 2)
                              | false => (pos, mag, 4)
                        khStrictSetForceOpt khReifyFrac acc m (some kf)
          match accOpt, khPingBigNat (Nat.shiftRight diff 16), khPingBigNat (Nat.shiftRight cur 16), khReifyNat (Nat.add m 1) with
          | some a', some d', some c', some m' => khUnpackLcQ4Aux fuel d' c' m' a'
          | _, _, _, _ => khTrieToList acc


def khUnpackLcQ4 (packed : ℕ) : KhCobLinComb :=
  match Nat.beq packed khZeroLc64 with
  | true => []
  | false =>
      let raw := khUnpackLcQ4Aux 64 (Nat.xor packed khZeroLc64) packed 0 .empty
      (khReifyList some raw).getD raw


def khExtractLanesAux : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℤ) → List (ℕ × ℤ)
  | 0, _, _, _, acc => acc.reverse
  | fuel + 1, df, cur, m, acc =>
      match Nat.beq df 0 with
      | true => acc.reverse
      | false =>
          let acc' :=
            match Nat.beq (Nat.land df 65535) 0 with
            | true => acc
            | false =>
                let v4 : ℤ := Int.sub (Int.ofNat (Nat.land cur 65535)) 32768
                match khReifyInt v4 with
                | some v4' => (m, v4') :: acc
                | none => (m, v4) :: acc
          match khPingBigNat (Nat.shiftRight df 16), khPingBigNat (Nat.shiftRight cur 16), khReifyNat (Nat.add m 1) with
          | some df', some cur', some m' => khExtractLanesAux fuel df' cur' m' acc'
          | _, _, _ => acc'.reverse


def khExtractLanes (pk : ℕ) : List (ℕ × ℤ) :=
  khExtractLanesAux 64 (Nat.xor pk khZeroLc64) pk 0 []


def khWalkOpenFast (matchAdj : ℕ → ℕ) (glueAdj : ℕ → Option ℕ) :
    ℕ → ℕ → List ℕ → (ℕ × List ℕ)
  | 0, cur, vis => (cur, cur :: vis)
  | fuel + 1, cur, vis =>
      let nxtM := matchAdj cur
      let vis' := cur :: nxtM :: vis
      match glueAdj nxtM with
      | none => (nxtM, vis')
      | some nxtG => khWalkOpenFast matchAdj glueAdj fuel nxtG vis'


def khWalkLoopFast (matchAdj : ℕ → ℕ) (glueAdj : ℕ → Option ℕ) :
    ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | fuel + 1, cur, acc =>
      match khNatMemFast cur acc with
      | true => acc
      | false =>
          let nxtM := matchAdj cur
          let acc' := cur :: nxtM :: acc
          match glueAdj nxtM with
          | none => acc'
          | some nxtG => khWalkLoopFast matchAdj glueAdj fuel nxtG acc'


def khSmoothCrossingFast (B : List ℕ) (M : KhMatching) (c : Crossing) (res : Bool) : KhSmoothData :=
  let kB := B.length
  let nNodes := Nat.add kB 4
  let cArcs := [c.1, c.2.1, c.2.2.1, c.2.2.2.1]
  let nodeLbl : List ℕ := B ++ cArcs
  let distinctLbls := khDedupSortedNatFast (sortNatListFast nodeLbl)
  let rfPairList := khReifyList (khReifyPair khReifyNat khReifyNat)
  match khFoldlOpt (khReifyPair rfPairList rfPairList) (fun acc lbl =>
    match acc with
    | (gs, ops) =>
        let occs := (List.range nNodes).filter (fun nd => Nat.beq (nodeLbl.getD nd 0) lbl)
        match occs with
        | [n1, n2] => (gs ++ [(n1, n2)], ops)
        | [n1] => (gs, ops ++ [(lbl, n1)])
        | _ => (gs, ops)) ([], []) distinctLbls with
  | (glues, openPairs) =>
      let bIdxOf (u : ℕ) : ℕ := ((List.range kB).find? (fun i => Nat.beq (B.getD i 0) u)).getD 0
      let matchAdj (nd : ℕ) : ℕ :=
        match Nat.ble (Nat.add nd 1) kB with
        | true => bIdxOf (khPartnerFast M (B.getD nd 0))
        | false =>
            let j := Nat.sub nd kB
            let j' :=
              match res with
              | true => match j with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
              | false => match j with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
            Nat.add kB j'
      let glueAdj (nd : ℕ) : Option ℕ :=
        match glues.find? (fun p => match p with | (n1, n2) => Nat.beq n1 nd || Nat.beq n2 nd) with
        | some (n1, n2) => some (match Nat.beq n1 nd with | true => n2 | false => n1)
        | none => none
      let bNew := openPairs.map Prod.fst
      match khFoldlOpt (khReifyPair khForceListNatSpine rfPairList) (fun acc p =>
        match acc, p with
        | (vis, mAcc), (lbl, startNd) =>
            match khNatMemFast startNd vis with
            | true => (vis, mAcc)
            | false =>
                match khWalkOpenFast matchAdj glueAdj (Nat.add nNodes 1) startNd vis with
                | (endNd, vis') =>
                    let endLbl := (openPairs.find? (fun q => Nat.beq q.2 endNd)).map Prod.fst |>.getD lbl
                    let pair := match Nat.ble lbl endLbl with | true => (lbl, endLbl) | false => (endLbl, lbl)
                    (vis', pair :: mAcc)) ([], []) openPairs with
      | (visAfterOpen, mNewRaw) =>
          let mNew := khSortPairsNatFast mNewRaw
          match khFoldlOpt (khReifyPair khForceListNatSpine (khReifyList khForceListNatSpine)) (fun acc nd =>
            match acc with
            | (vis, lAcc) =>
                match khNatMemFast nd vis with
                | true => (vis, lAcc)
                | false =>
                    let comp := sortNatListFast (khWalkLoopFast matchAdj glueAdj (Nat.add nNodes 1) nd [])
                    (vis ++ comp, lAcc ++ [comp])) (visAfterOpen, []) (List.range nNodes) with
          | (_, loops) =>
              let rawSm : KhSmoothData := { bNew := bNew, mNew := mNew, loops := loops, glues := glues, openPairs := openPairs }
              (khReifySmooth rawSm).getD rawSm


def sortNatListSmallRaw : List ℕ → List ℕ → List ℕ
  | [], acc => acc
  | y :: ys, acc => sortNatListSmallRaw ys (khInsertSortedNatFast y acc)


def sortNatListSmall (xs : List ℕ) : List ℕ :=
  let raw := sortNatListSmallRaw xs []
  (khForceListNatSpine raw).getD raw


def khTraceCycleMask (M0 M1 : KhMatching) : ℕ → ℕ → ℕ → List ℕ → (ℕ × List ℕ)
  | 0, _, cycM, acc => (cycM, acc)
  | fuel + 1, cur, cycM, acc =>
      match Nat.beq (Nat.land (Nat.shiftRight cycM cur) 1) 1 with
      | true => (cycM, acc)
      | false =>
          let nxt := khPartnerFast M0 cur
          let cycM' := Nat.lor cycM (Nat.lor (Nat.shiftLeft 1 cur) (Nat.shiftLeft 1 nxt))
          match khPingBigNat cycM' with
          | some cmF => khTraceCycleMask M0 M1 fuel (khPartnerFast M1 nxt) cmF (cur :: nxt :: acc)
          | none => khTraceCycleMask M0 M1 fuel (khPartnerFast M1 nxt) cycM' (cur :: nxt :: acc)


def khCyclesOfMatchingsFast (M0 M1 : KhMatching) : List (List ℕ) :=
  let rawPts := M0.flatMap (fun p => match p with | (u, v) => [u, v])
  match rawPts.all (fun x => Nat.ble x 511) && (M1.flatMap (fun p => match p with | (u, v) => [u, v])).all (fun x => Nat.ble x 511) with
  | false => khCyclesOfMatchings M0 M1
  | true =>
      let pts := sortNatListSmall rawPts
      let fuel := Nat.add pts.length 1
      let rec go : List ℕ → ℕ → List (List ℕ) → List (List ℕ)
        | [], _, acc => acc.reverse
        | p :: rest, visM, acc =>
            match Nat.beq (Nat.land (Nat.shiftRight visM p) 1) 1 with
            | true => go rest visM acc
            | false =>
                match khTraceCycleMask M0 M1 fuel p 0 [] with
                | (cycM, cRaw) =>
                    let c := sortNatListSmall cRaw
                    let visM' := Nat.lor visM cycM
                    match khPingBigNat visM' with
                    | some vmF => go rest vmF (c :: acc)
                    | none => go rest visM' (c :: acc)
      let raw := go pts 0 []
      (khReifyList (khForceListNatSpine) raw).getD raw


def khInitParByte32 : ℕ := 0x1f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100

def khMaskAllBytes32 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff


def khUfFindByte (parW : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x =>
      let px := Nat.land (Nat.shiftRight parW (Nat.shiftLeft x 3)) 255
      match Nat.beq px x with
      | true => x
      | false => khUfFindByte parW fuel px


def khUfUnionByte (parW nVerts x y : ℕ) : ℕ :=
  let rx := khUfFindByte parW nVerts x
  let ry := khUfFindByte parW nVerts y
  match Nat.beq rx ry with
  | true => parW
  | false =>
      let sh := Nat.shiftLeft rx 3
      let cleared := Nat.land parW (Nat.xor khMaskAllBytes32 (Nat.shiftLeft 255 sh))
      let res := Nat.lor cleared (Nat.shiftLeft (Nat.land ry 255) sh)
      (khPingBigNat res).getD res


def khBuildVRootByte : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => (khPingBigNat acc).getD acc
  | rem + 1, v, parW, acc =>
      let nV := Nat.add v (Nat.add rem 1)
      let rv := khUfFindByte parW nV v
      let acc' := Nat.lor acc (Nat.shiftLeft (Nat.land rv 255) (Nat.shiftLeft v 3))
      match khPingBigNat acc', khReifyNat (Nat.add v 1) with
      | some aF, some v' => khBuildVRootByte rem v' parW aF
      | _, _ => acc'


def khRootMaskIndex (cycs : List (List ℕ)) : List ℕ :=
  let raw := cycs.map (fun c => khFoldlOpt khPingBigNat (fun m x => Nat.lor m (Nat.shiftLeft 1 x)) 0 c)
  (khReifyList khPingBigNat raw).getD raw


def khCycleIdxFromMasks : ℕ → List ℕ → ℕ → ℕ
  | _, [], _ => 0
  | i, cm :: rest, p =>
      match Nat.beq (Nat.land (Nat.shiftRight cm p) 1) 1 with
      | true => i
      | false => khCycleIdxFromMasks (Nat.add i 1) rest p


abbrev KhHorizCompDesc : Type :=
  List ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ)


def khBuildHorizTopo (B : List ℕ) (c01 cOut : List (List ℕ))
    (sm0 sm1 : KhSmoothData) (res0 res1 : Bool) : Option (List KhHorizCompDesc) :=
  match res0 && !res1 with
  | true => none
  | false =>
      let kB := B.length
      let nF := c01.length
      let xCnt := match khBoolEq res0 res1 with | true => 2 | false => 1
      let nL0 := sm0.loops.length
      let nL1 := sm1.loops.length
      let nVerts := Nat.add (Nat.add nF xCnt) (Nat.add nL0 nL1)
      match Nat.ble nVerts 32 && B.all (fun x => Nat.ble x 511) with
      | true =>
          let c01Masks := khRootMaskIndex c01
          let nodeDisk (nd : ℕ) : ℕ :=
            match Nat.ble (Nat.add nd 1) kB with
            | true => khCycleIdxFromMasks 0 c01Masks (B.getD nd 0)
            | false =>
                let j := Nat.sub nd kB
                match !res0 && !res1 with
                | true => match Nat.ble (Nat.add j 1) 2 with | true => nF | false => Nat.add nF 1
                | false =>
                    match res0 && res1 with
                    | true => match Nat.beq j 0 || Nat.beq j 3 with | true => nF | false => Nat.add nF 1
                    | false => nF
          let par1 := khFoldlOpt khPingBigNat (fun p e =>
            match e with | (n1, n2) => khUfUnionByte p nVerts (nodeDisk n1) (nodeDisk n2)) khInitParByte32 sm0.glues
          let par2 := khFoldlOpt khPingBigNat (fun p i =>
            khFoldlOpt khPingBigNat
              (fun p' nd => khUfUnionByte p' nVerts (Nat.add (Nat.add nF xCnt) i) (nodeDisk nd)) p (sm0.loops.getD i [])) par1 (List.range nL0)
          let par3 := khFoldlOpt khPingBigNat (fun p i =>
            khFoldlOpt khPingBigNat
              (fun p' nd => khUfUnionByte p' nVerts (Nat.add (Nat.add (Nat.add nF xCnt) nL0) i) (nodeDisk nd)) p (sm1.loops.getD i [])) par2 (List.range nL1)
          let vRootW := khBuildVRootByte nVerts 0 par3 0
          let getRoot (v : ℕ) : ℕ := Nat.land (Nat.shiftRight vRootW (Nat.shiftLeft v 3)) 255
          let vList := List.range nVerts
          let roots := vList.filter (fun r => Nat.beq (getRoot r) r)
          let edgeRoots := sm0.glues.map (fun e => getRoot (nodeDisk e.1))
          let ndOfLbl (lbl : ℕ) : ℕ :=
            ((sm0.openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0
          let outRootVals := cOut.map (fun cyc => getRoot (nodeDisk (ndOfLbl (cyc.headD 0))))
          let nOut := outRootVals.length
          let rec buildComps : List ℕ → List KhHorizCompDesc → Option (List KhHorizCompDesc)
            | [], acc => some acc.reverse
            | r :: rs, acc =>
                let vCnt := (vList.filter (fun v => Nat.beq (getRoot v) r)).length
                let eCnt := (edgeRoots.filter (Nat.beq r)).length
                let outIdxs := (List.range nOut).filter (fun idx => Nat.beq (outRootVals.getD idx 256) r)
                let kOut := outIdxs.length
                match Nat.ble (Nat.add kOut vCnt) (Nat.add 2 eCnt) with
                | false => none
                | true =>
                    let twoG := Nat.sub (Nat.add 2 eCnt) (Nat.add kOut vCnt)
                    match Nat.beq (Nat.land twoG 1) 0 with
                    | false => none
                    | true =>
                        let g := Nat.shiftRight twoG 1
                        let wt := Nat.shiftLeft 1 g
                        let fIdxs := (List.range nF).filter (fun i => Nat.beq (getRoot i) r)
                        let caps := (List.range nL0).filter (fun i => Nat.beq (getRoot (Nat.add (Nat.add nF xCnt) i)) r)
                        let cups := (List.range nL1).filter (fun i => Nat.beq (getRoot (Nat.add (Nat.add (Nat.add nF xCnt) nL0) i)) r)
                        let allCaps1 := khSumNatListFast (caps.map (fun i => Nat.shiftLeft 1 i))
                        let allOut1 := khSumNatListFast (outIdxs.map (fun idx => Nat.shiftLeft 1 idx))
                        let extraOpts : List (ℕ × ℕ × ℕ) :=
                          [(0, allCaps1, 0)] ++
                          caps.map (fun i => (1, Nat.sub allCaps1 (Nat.shiftLeft 1 i), 0)) ++
                          cups.map (fun j => (1, allCaps1, Nat.shiftLeft 1 j))
                        let fIdxs' := (khForceListNatSpine fIdxs).getD fIdxs
                        let outIdxs' := (khForceListNatSpine outIdxs).getD outIdxs
                        let rfEO := khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat))
                        let extraOpts' := (rfEO extraOpts).getD extraOpts
                        buildComps rs ((fIdxs', g, wt, kOut, allOut1, outIdxs', extraOpts') :: acc)
          buildComps roots []
      | false =>
          let nodeDisk (nd : ℕ) : ℕ :=
            match Nat.ble (Nat.add nd 1) kB with
            | true => khCycleIdxOfPtFast c01 (B.getD nd 0)
            | false =>
                let j := Nat.sub nd kB
                match !res0 && !res1 with
                | true => match Nat.ble (Nat.add j 1) 2 with | true => nF | false => Nat.add nF 1
                | false =>
                    match res0 && res1 with
                    | true => match Nat.beq j 0 || Nat.beq j 3 with | true => nF | false => Nat.add nF 1
                    | false => nF
          let par0 := List.range nVerts
          let rfPar := khReifyList khReifyNat
          let par1 := khFoldlOpt rfPar (fun p e => match e with | (n1, n2) => khUfUnionFast p (nodeDisk n1) (nodeDisk n2)) par0 sm0.glues
          let par2 := khFoldlOpt rfPar (fun p i =>
            khFoldlOpt rfPar (fun p' nd => khUfUnionFast p' (Nat.add (Nat.add nF xCnt) i) (nodeDisk nd)) p (sm0.loops.getD i [])) par1 (List.range nL0)
          let par3 := khFoldlOpt rfPar (fun p i =>
            khFoldlOpt rfPar (fun p' nd => khUfUnionFast p' (Nat.add (Nat.add (Nat.add nF xCnt) nL0) i) (nodeDisk nd)) p (sm1.loops.getD i [])) par2 (List.range nL1)
          let vRoot := (List.range nVerts).map (fun v => khUfFindFast par3 nVerts v)
          let roots := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
          let edges := sm0.glues.map (fun e => nodeDisk e.1)
          let ndOfLbl (lbl : ℕ) : ℕ :=
            ((sm0.openPairs.find? (fun p => Nat.beq p.1 lbl)).map Prod.snd).getD 0
          let outRoots := cOut.map (fun cyc => nodeDisk (ndOfLbl (cyc.headD 0)))
          let rec buildCompsSlow : List ℕ → List KhHorizCompDesc → Option (List KhHorizCompDesc)
            | [], acc => some acc.reverse
            | r :: rs, acc =>
                let vCnt := ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length
                let eCnt := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
                let outIdxs := (List.range outRoots.length).filter (fun idx =>
                  Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)
                let kOut := outIdxs.length
                match Nat.ble (Nat.add kOut vCnt) (Nat.add 2 eCnt) with
                | false => none
                | true =>
                    let twoG := Nat.sub (Nat.add 2 eCnt) (Nat.add kOut vCnt)
                    match Nat.beq (Nat.land twoG 1) 0 with
                    | false => none
                    | true =>
                        let g := Nat.shiftRight twoG 1
                        let wt := Nat.shiftLeft 1 g
                        let fIdxs := (List.range nF).filter (fun i => Nat.beq (vRoot.getD i 0) r)
                        let caps := (List.range nL0).filter (fun i => Nat.beq (vRoot.getD (Nat.add (Nat.add nF xCnt) i) 0) r)
                        let cups := (List.range nL1).filter (fun i => Nat.beq (vRoot.getD (Nat.add (Nat.add (Nat.add nF xCnt) nL0) i) 0) r)
                        let allCaps1 := khSumNatListFast (caps.map (fun i => Nat.shiftLeft 1 i))
                        let allOut1 := khSumNatListFast (outIdxs.map (fun idx => Nat.shiftLeft 1 idx))
                        let extraOpts : List (ℕ × ℕ × ℕ) :=
                          [(0, allCaps1, 0)] ++
                          caps.map (fun i => (1, Nat.sub allCaps1 (Nat.shiftLeft 1 i), 0)) ++
                          cups.map (fun j => (1, allCaps1, Nat.shiftLeft 1 j))
                        buildCompsSlow rs ((fIdxs, g, wt, kOut, allOut1, outIdxs, extraOpts) :: acc)
          buildCompsSlow roots []

def khEvalHorizTopo (topoOpt : Option (List KhHorizCompDesc)) (maskF : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) :=
  match topoOpt with
  | none => []
  | some comps =>
      let rfQuad := khReifyList (khReifyPair khReifyNat (khReifyPair khReifyNat (khReifyPair khReifyNat khReifyNat)))
      khFoldlOpt rfQuad
        (fun acc comp =>
          match acc.isEmpty with
          | true => []
          | false =>
              match comp with
              | (fIdxs, g, wt, kOut, allOut1, outIdxs, extraOpts) =>
                  let baseDots := (fIdxs.filter (khTestBitFast maskF)).length
                  let d0 := Nat.add baseDots g
                  let compChoices : List (ℕ × ℕ × ℕ × ℕ) :=
                    extraOpts.flatMap (fun eo =>
                      match eo with
                      | (exD, b0M, b1M) =>
                          let totD := Nat.add d0 exD
                          match Nat.beq kOut 0 with
                          | true => match Nat.beq totD 1 with | true => [(b0M, b1M, 0, wt)] | false => []
                          | false =>
                              match Nat.ble 2 totD with
                              | true => []
                              | false =>
                                  match Nat.beq totD 1 with
                                  | true => [(b0M, b1M, allOut1, wt)]
                                  | false => outIdxs.map (fun idx => (b0M, b1M, Nat.sub allOut1 (Nat.shiftLeft 1 idx), wt)))
                  match compChoices.isEmpty with
                  | true => []
                  | false =>
                      acc.flatMap (fun qA =>
                        match qA with
                        | (b0A, b1A, mA, wA) =>
                            compChoices.map (fun qC =>
                              match qC with
                              | (b0C, b1C, mC, wC) =>
                                  (Nat.add b0A b0C, Nat.add b1A b1C, Nat.add mA mC, Nat.mul wA wC))))
        [(0, 0, 0, 1)] comps


abbrev KhCompSurfDesc : Type := List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ


def khBuildComposeTopo (M0 M1 M2 : KhMatching) : Option (List KhCompSurfDesc) :=
  let c01 := khCyclesOfMatchingsFast M0 M1
  let c12 := khCyclesOfMatchingsFast M1 M2
  let c02 := khCyclesOfMatchingsFast M0 M2
  let n01 := c01.length
  let n12 := c12.length
  let nVerts := Nat.add n01 n12
  match Nat.ble nVerts 30 && (M1.isEmpty || (Nat.ble 1 n01 && Nat.ble 1 n12)) &&
        M1.all (fun p => Nat.ble p.1 511 && Nat.ble p.2 511) with
  | true =>
      let c01Masks := khRootMaskIndex c01
      let c12Masks := khRootMaskIndex c12
      let parentW := khFoldlOpt khPingBigNat (fun par e =>
        khUfUnionByte par nVerts
          (khCycleIdxFromMasks 0 c01Masks e.1)
          (Nat.add n01 (khCycleIdxFromMasks 0 c12Masks e.1))) khInitParByte32 M1
      let vRootW := khBuildVRootByte nVerts 0 parentW 0
      let getRoot (v : ℕ) : ℕ := Nat.land (Nat.shiftRight vRootW (Nat.shiftLeft v 3)) 255
      let vList := List.range nVerts
      let roots := vList.filter (fun r => Nat.beq (getRoot r) r)
      let edgeRoots := M1.map (fun e => getRoot (khCycleIdxFromMasks 0 c01Masks e.1))
      let outRootVals := c02.map (fun cyc => getRoot (khCycleIdxFromMasks 0 c01Masks (cyc.headD 0)))
      let nOut := outRootVals.length
      let rec build : List ℕ → List KhCompSurfDesc → Option (List KhCompSurfDesc)
        | [], acc => some acc.reverse
        | r :: rs, acc =>
            let vCnt := (vList.filter (fun v => Nat.beq (getRoot v) r)).length
            let eCnt := (edgeRoots.filter (Nat.beq r)).length
            let outIdxs := (List.range nOut).filter (fun idx => Nat.beq (outRootVals.getD idx 256) r)
            let kOut := outIdxs.length
            match Nat.ble (Nat.add kOut vCnt) (Nat.add 2 eCnt) with
            | false => none
            | true =>
                let twoG := Nat.sub (Nat.add 2 eCnt) (Nat.add kOut vCnt)
                match Nat.beq (Nat.land twoG 1) 0 with
                | false => none
                | true =>
                    let g := Nat.shiftRight twoG 1
                    let wt := Nat.shiftLeft 1 g
                    let i01s := (List.range n01).filter (fun i => Nat.beq (getRoot i) r)
                    let j12s := (List.range n12).filter (fun j => Nat.beq (getRoot (Nat.add n01 j)) r)
                    let allOnes := khSumNatListFast (outIdxs.map (fun idx => Nat.shiftLeft 1 idx))
                    let i01s' := (khForceListNatSpine i01s).getD i01s
                    let j12s' := (khForceListNatSpine j12s).getD j12s
                    let outIdxs' := (khForceListNatSpine outIdxs).getD outIdxs
                    build rs ((i01s', j12s', g, wt, kOut, allOnes, outIdxs') :: acc)
      build roots []
  | false =>
      let initParent := List.range nVerts
      let parent := khFoldlOpt (khReifyList khReifyNat) (fun par e =>
        khUfUnionFast par (khCycleIdxOfPtFast c01 e.1) (Nat.add n01 (khCycleIdxOfPtFast c12 e.1))) initParent M1
      let vRoot := (List.range nVerts).map (fun v => khUfFindFast parent nVerts v)
      let roots := (List.range nVerts).filter (fun r => Nat.beq (vRoot.getD r r) r)
      let edges := M1.map (fun e => khCycleIdxOfPtFast c01 e.1)
      let outRoots := c02.map (fun cyc => khCycleIdxOfPtFast c01 (cyc.headD 0))
      let rec buildSlow : List ℕ → List KhCompSurfDesc → Option (List KhCompSurfDesc)
        | [], acc => some acc.reverse
        | r :: rs, acc =>
            let vCnt := ((List.range nVerts).filter (fun v => Nat.beq (vRoot.getD v 0) r)).length
            let eCnt := (edges.filter (fun e => Nat.beq (vRoot.getD e 0) r)).length
            let outIdxs := (List.range outRoots.length).filter (fun idx =>
              Nat.beq (vRoot.getD (outRoots.getD idx 0) 0) r)
            let kOut := outIdxs.length
            match Nat.ble (Nat.add kOut vCnt) (Nat.add 2 eCnt) with
            | false => none
            | true =>
                let twoG := Nat.sub (Nat.add 2 eCnt) (Nat.add kOut vCnt)
                match Nat.beq (Nat.land twoG 1) 0 with
                | false => none
                | true =>
                    let g := Nat.shiftRight twoG 1
                    let wt := Nat.shiftLeft 1 g
                    let i01s := (List.range n01).filter (fun i => Nat.beq (vRoot.getD i 0) r)
                    let j12s := (List.range n12).filter (fun j => Nat.beq (vRoot.getD (Nat.add n01 j) 0) r)
                    let allOnes := khSumNatListFast (outIdxs.map (fun idx => Nat.shiftLeft 1 idx))
                    buildSlow rs ((i01s, j12s, g, wt, kOut, allOnes, outIdxs) :: acc)
      buildSlow roots []


def khEvalComposeTopo (topoOpt : Option (List KhCompSurfDesc)) (mask01 mask12 : ℕ) :
    List (ℕ × ℕ) :=
  match topoOpt with
  | none => []
  | some comps =>
      khFoldlOpt (khReifyList (khReifyPair khReifyNat khReifyNat))
        (fun res comp =>
          match res.isEmpty with
          | true => []
          | false =>
              match comp with
              | (i01s, j12s, g, wt, kOut, allOnes, outIdxs) =>
                  let dSum := Nat.add (i01s.filter (khTestBitFast mask01)).length (j12s.filter (khTestBitFast mask12)).length
                  let totD := Nat.add dSum g
                  match Nat.beq kOut 0 with
                  | true =>
                      match Nat.beq totD 1 with
                      | false => []
                      | true => res.map (fun p => match p with | (m, c) => (m, Nat.mul c wt))
                  | false =>
                      match Nat.ble 2 totD with
                      | true => []
                      | false =>
                          match Nat.beq totD 1 with
                          | true => res.map (fun p => match p with | (m, c) => (Nat.add m allOnes, Nat.mul c wt))
                          | false =>
                              outIdxs.flatMap (fun idx =>
                                let subMask := Nat.sub allOnes (Nat.shiftLeft 1 idx)
                                res.map (fun p => match p with | (m, c) => (Nat.add m subMask, Nat.mul c wt))))
        [(0, 1)] comps


def khIsStrictIncInt : List ℤ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => khIntLe (Int.add a 1) b && khIsStrictIncInt (b :: rest)


def khHashMatchingAux : KhMatching → ℕ → ℕ
  | [], h => Nat.land h 4095
  | (u, v) :: rest, h =>
      let h1 := Nat.land (Nat.xor (Nat.mul h 131) (Nat.add (Nat.mul u 17) v)) 4095
      khHashMatchingAux rest h1


def khInsertIntSorted (z : ℤ) : List ℤ → List ℤ
  | [] => [z]
  | x :: xs =>
      match khIntEq z x with
      | true => x :: xs
      | false =>
          match khIntLe z x with
          | true => z :: x :: xs
          | false => x :: khInsertIntSorted z xs


def khInternAttachLoop :
    List KhTangleDeg → ℕ → KhVec256 KhMatching → KhNatTrie (List (KhMatching × ℕ)) → KhNatTrie (ℕ × ℕ) →
    Option (ℕ × KhVec256 KhMatching × KhNatTrie (ℕ × ℕ))
  | [], cnt, mVec, _, mwTr => some (cnt, mVec, mwTr)
  | d :: ds, cnt, mVec, hTbl, mwTr =>
      let nO := d.objs.length
      match Nat.ble nO 4096 with
      | false => none
      | true =>
          let rfBkt := khReifyHead (khReifyPair khReifyMatching khReifyNat)
          let rec objLoop : ℕ → List (KhMatching × ℤ) → ℕ → KhVec256 KhMatching →
              KhNatTrie (List (KhMatching × ℕ)) → ℕ →
              Option (ℕ × KhVec256 KhMatching × KhNatTrie (List (KhMatching × ℕ)) × ℕ)
            | _, [], c, mV, hT, mw =>
                match khPingBigNat mw with
                | some mw' => some (c, mV, hT, mw')
                | none => none
            | idx, (M, _) :: rest, c, mV, hT, mw =>
                let hk := khHashMatchingAux M 7
                let bkt := (khTrieGetFast hT hk).getD []
                match bkt.find? (fun p => khMatchingEq M p.1) with
                | some (_, mid) =>
                    let mw' := Nat.lor mw (Nat.shiftLeft mid (Nat.shiftLeft idx 4))
                    match khReifyNat (Nat.add idx 1), khPingBigNat mw' with
                    | some idx', some mwFin => objLoop idx' rest c mV hT mwFin
                    | _, _ => none
                | none =>
                    match Nat.ble 256 c with
                    | true => none
                    | false =>
                        let mw' := Nat.lor mw (Nat.shiftLeft c (Nat.shiftLeft idx 4))
                        match khReifyNat (Nat.add idx 1), khReifyNat (Nat.add c 1),
                              khVec256SetOpt khReifyMatching mV c M,
                              khStrictSetForceOpt rfBkt hT hk (some ((M, c) :: bkt)),
                              khPingBigNat mw' with
                        | some idx', some c', some mV', some hT', some mwFin =>
                            objLoop idx' rest c' mV' hT' mwFin
                        | _, _, _, _, _ => none
          match objLoop 0 d.objs cnt mVec hTbl 0 with
          | none => none
          | some (cnt', mVec', hTbl', mw) =>
              match khStrictSetForceOpt (khReifyPair khReifyNat khPingBigNat) mwTr (khEncodeInt d.h) (some (nO, mw)) with
              | some mwTr' => khInternAttachLoop ds cnt' mVec' hTbl' mwTr'
              | none => none


def khBuildSmVecLoop (bPrev : List ℕ) (c : Crossing) (mVec : KhVec256 KhMatching) :
    ℕ → ℕ → KhVec256 (KhSmoothData × KhSmoothData) → Option (KhVec256 (KhSmoothData × KhSmoothData))
  | 0, _, smVec => some smVec
  | rem + 1, i, smVec =>
      let M := khVec256Get mVec i
      let sm0 := khSmoothCrossingFast bPrev M c false
      let sm1 := khSmoothCrossingFast bPrev M c true
      match Nat.ble sm0.loops.length 2 && Nat.ble sm1.loops.length 2 with
      | false => none
      | true =>
          match khVec256SetOpt (khReifyPair khReifySmooth khReifySmooth) smVec i (sm0, sm1),
                khReifyNat (Nat.add i 1) with
          | some smVec', some i' => khBuildSmVecLoop bPrev c mVec rem i' smVec'
          | _, _ => none


def khBuildAttachObjsLoop (win : Option (ℤ × ℤ)) (h0 q0 h1 q1 : ℤ)
    (smVec : KhVec256 (KhSmoothData × KhSmoothData))
    (midWordsTrie : KhNatTrie (ℕ × ℕ)) :
    List KhTangleDeg →
    KhNatTrie (ℕ × List (KhMatching × ℤ)) →
    KhNatTrie (ℕ × ℕ) →
    List ℤ →
    Option (KhNatTrie (ℕ × List (KhMatching × ℤ)) × KhNatTrie (ℕ × ℕ) × List ℤ)
  | [], nTr, iwTr, hs => some (nTr, iwTr, hs)
  | d :: ds, nTr, iwTr, hs =>
      let h := d.h
      let hEnc := khEncodeInt h
      let mw := ((khTrieGetFast midWordsTrie hEnc).getD (0, 0)).2
      let rfObjBucket := khReifyPair khReifyNat (khReifyHead (khReifyPair (khReifyHead some) khReifyInt))
      let rec idxLoop : ℕ → List (KhMatching × ℤ) →
          KhNatTrie (ℕ × List (KhMatching × ℤ)) → ℕ → ℕ → List ℤ →
          Option (KhNatTrie (ℕ × List (KhMatching × ℤ)) × ℕ × ℕ × List ℤ)
        | _, [], nT, iwF, iwT, hAcc =>
            match khPingBigNat iwF, khPingBigNat iwT with
            | some f', some t' => some (nT, f', t', hAcc)
            | _, _ => none
        | idx, (_, q) :: rest, nT, iwF, iwT, hAcc =>
            let mid := Nat.land (Nat.shiftRight mw (Nat.shiftLeft idx 4)) 65535
            match khVec256Get smVec mid with
            | (smF, smT) =>
                let stepRes (dh dq : ℤ) (sm : KhSmoothData)
                    (nT_in : KhNatTrie (ℕ × List (KhMatching × ℤ))) (iw_in : ℕ) (hs_in : List ℤ) :
                    Option (KhNatTrie (ℕ × List (KhMatching × ℤ)) × ℕ × List ℤ) :=
                  let nh := Int.add h dh
                  let inWin := match win with
                    | none => true
                    | some (lo, hi) => khIntLe lo nh && khIntLe nh hi
                  match inWin with
                  | false => some (nT_in, iw_in, hs_in)
                  | true =>
                      let nhEnc := khEncodeInt nh
                      let lCnt := sm.loops.length
                      let hs_next := (khReifyList khReifyInt (khInsertIntSorted nh hs_in)).getD (khInsertIntSorted nh hs_in)
                      let rec bitsLoop : ℕ → ℕ →
                          KhNatTrie (ℕ × List (KhMatching × ℤ)) → ℕ →
                          Option (KhNatTrie (ℕ × List (KhMatching × ℤ)) × ℕ)
                        | 0, _, nTb, iwb => some (nTb, iwb)
                        | bRem + 1, bits, nTb, iwb =>
                            match (khTrieGetFast nTb nhEnc).getD (0, []) with
                            | (curLen, curRev) =>
                                match Nat.ble (Nat.add curLen 1) 4096 with
                                | false => none
                                | true =>
                                    let pop := khPopcountFast bits
                                    let nq := Int.sub (Int.add (Int.add q dq) (Int.mul 2 (Int.ofNat pop))) (Int.ofNat lCnt)
                                    let slot := Nat.shiftLeft (Nat.lor (Nat.shiftLeft idx 2) bits) 4
                                    let iwb' := Nat.lor iwb (Nat.shiftLeft (Nat.add curLen 1) slot)
                                    match khStrictSetForceOpt rfObjBucket nTb nhEnc (some (Nat.add curLen 1, (sm.mNew, nq) :: curRev)),
                                          khPingBigNat iwb',
                                          khReifyNat (Nat.add bits 1) with
                                    | some nTb', some iwbFin, some bits' => bitsLoop bRem bits' nTb' iwbFin
                                    | _, _, _ => none
                      match bitsLoop (Nat.shiftLeft 1 lCnt) 0 nT_in iw_in, khReifyList khReifyInt hs_next with
                      | some (nT_out, iw_out), some hsFin => some (nT_out, iw_out, hsFin)
                      | _, _ => none
                match stepRes h0 q0 smF nT iwF hAcc with
                | none => none
                | some (nT1, iwF', hAcc1) =>
                    match stepRes h1 q1 smT nT1 iwT hAcc1, khReifyNat (Nat.add idx 1) with
                    | some (nT2, iwT', hAcc2), some idx' => idxLoop idx' rest nT2 iwF' iwT' hAcc2
                    | _, _ => none
      match idxLoop 0 d.objs nTr 0 0 hs with
      | none => none
      | some (nTr', iwF, iwT, hs') =>
          match khStrictSetForceOpt (khReifyPair khPingBigNat khPingBigNat) iwTr hEnc (some (iwF, iwT)) with
          | some iwTr' => khBuildAttachObjsLoop win h0 q0 h1 q1 smVec midWordsTrie ds nTr' iwTr' hs'
          | none => none


def khBuildAttachHeader5 (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)) :
    Option KhAttachHeader5 :=
  match khIsStrictIncInt (T.degs.map KhTangleDeg.h) with
  | false => none
  | true =>
      let isPos := c.2.2.2.2
      match (match isPos with | true => ((0 : ℤ), (1 : ℤ), (1 : ℤ), (2 : ℤ)) | false => (-1, -2, 0, -1)) with
      | (h0, q0, h1, q1) =>
          let bPrev := T.frontier
          let allArcs := sortNatListFast (bPrev ++ [c.1, c.2.1, c.2.2.1, c.2.2.2.1])
          let bNewRaw := (khDedupSortedNatFast allArcs).filter (fun a =>
            Nat.beq ((allArcs.filter (Nat.beq a)).length) 1)
          match khReifyList khReifyNat bNewRaw with
          | none => none
          | some bNew =>
              match khInternAttachLoop T.degs 0 (khVec256Const []) .empty .empty with
              | none => none
              | some (nMs, mVec, midWordsTrie) =>
                  let emptySm : KhSmoothData := { bNew := [], mNew := [], loops := [], glues := [], openPairs := [] }
                  match khBuildSmVecLoop bPrev c mVec nMs 0 (khVec256Const (emptySm, emptySm)) with
                  | none => none
                  | some smVec =>
                      match khBuildAttachObjsLoop win h0 q0 h1 q1 smVec midWordsTrie T.degs .empty .empty [] with
                      | none => none
                      | some (newObjsTrie, idxWordsTrie, sortedHs) =>
                          let sortedObjsRaw := sortedHs.map (fun nh =>
                            let oRaw := match khTrieGetFast newObjsTrie (khEncodeInt nh) with
                              | some (_, rev) => rev.reverse
                              | none => []
                            let oReified := (khReifyList (khReifyPair (khReifyHead some) khReifyInt) oRaw).getD oRaw
                            (nh, oReified))
                          match khReifyList (khReifyPair khReifyInt (khReifyHead some)) sortedObjsRaw with
                          | none => none
                          | some sortedObjs =>
                              some {
                                bPrev := bPrev, bNew := bNew, h0 := h0, h1 := h1,
                                nMs := nMs, mVec := mVec, smVec := smVec,
                                midWordsTrie := midWordsTrie, idxWordsTrie := idxWordsTrie,
                                sortedObjs := sortedObjs
                              }


def khPackQuadsByBB : List (ℕ × ℕ × ℕ × ℕ) → ℕ → KhVec16 ℕ → ℕ → Option (KhVec16 ℕ × ℕ)
  | [], _, vec, mask => some (vec, mask)
  | (b0, b1, outM, wt) :: rest, scaleWt, vec, mask =>
      match Nat.beq wt 0 with
      | true => khPackQuadsByBB rest scaleWt vec mask
      | false =>
          match Nat.ble 4 b0 || Nat.ble 4 b1 || Nat.ble 64 outM with
          | true => none
          | false =>
              let mag := Nat.mul scaleWt wt
              match Nat.ble 128 mag with
              | true => none
              | false =>
                  let slot := Nat.lor (Nat.shiftLeft b0 2) b1
                  let curW := khVec16Get vec slot
                  let sh := Nat.shiftLeft outM 4
                  let curLane := Nat.land (Nat.shiftRight curW sh) 65535
                  match Nat.ble (Nat.add curLane mag) 127 with
                  | false => none
                  | true =>
                      let nextW := Nat.add curW (Nat.shiftLeft mag sh)
                      let mask' := Nat.lor mask (Nat.shiftLeft 1 slot)
                      match khVec16SetOpt khPingBigNat vec slot nextW, khReifyNat mask' with
                      | some vec', some mFin => khPackQuadsByBB rest scaleWt vec' mFin
                      | _, _ => none

def khExtractBBVecAux : ℕ → ℕ → KhVec16 ℕ → List ((ℕ × ℕ) × ℕ) → List ((ℕ × ℕ) × ℕ)
  | 0, _, _, acc => acc
  | fuel + 1, mask, vec, acc =>
      match Nat.beq mask 0 with
      | true => acc
      | false =>
          let slot := khCtzBin 4 mask 0
          let mask' := Nat.sub mask (Nat.shiftLeft 1 slot)
          let w := khVec16Get vec slot
          let acc' :=
            match Nat.beq w 0 with
            | true => acc
            | false => ((Nat.shiftRight slot 2, Nat.land slot 3), w) :: acc
          match khReifyNat mask' with
          | some mFin => khExtractBBVecAux fuel mFin vec acc'
          | none => khExtractBBVecAux fuel mask' vec acc'


def khAddEdgeRowVec (rv : KhVec4096 (KhNatTrie ℕ)) (activeNs : KhNatTrie Bool)
    (ns nt : ℕ) (deltaPk : ℕ) : Option (KhVec4096 (KhNatTrie ℕ) × KhNatTrie Bool) :=
  match Nat.beq deltaPk khZeroLc64 with
  | true => some (rv, activeNs)
  | false =>
      let rTrie := khVec4096Get rv ns
      match khTrieGetFast rTrie nt with
      | none =>
          let actOpt : Option (KhNatTrie Bool) :=
            match khTrieIsNil rTrie with
            | true => khStrictSetForceOpt khReifyBool activeNs ns (some true)
            | false => some activeNs
          match khStrictSetForceOpt khPingBigNat rTrie nt (some deltaPk), actOpt with
          | some rTrie', some activeNs' =>
              match khVec4096SetOpt khReifyTrie rv ns rTrie' with
              | some rv' => some (rv', activeNs')
              | none => none
          | _, _ => none
      | some curPk =>
          let sumPk := Nat.sub (Nat.add curPk deltaPk) khZeroLc64
          match khCheckLanesIn128 sumPk with
          | false => none
          | true =>
              match Nat.beq sumPk khZeroLc64 with
              | true =>
                  match khStrictSetForceOpt khPingBigNat rTrie nt none with
                  | none => none
                  | some rTrie' =>
                      let actOpt : Option (KhNatTrie Bool) :=
                        match khTrieIsNil rTrie' with
                        | true => khStrictSetForceOpt khReifyBool activeNs ns none
                        | false => some activeNs
                      match khVec4096SetOpt khReifyTrie rv ns rTrie', actOpt with
                      | some rv', some activeNs' => some (rv', activeNs')
                      | _, _ => none
              | false =>
                  match khStrictSetForceOpt khPingBigNat rTrie nt (some sumPk) with
                  | none => none
                  | some rTrie' =>
                      match khVec4096SetOpt khReifyTrie rv ns rTrie' with
                      | some rv' => some (rv', activeNs)
                      | none => none


def khAttachHorizResLoop (hdr : KhAttachHeader5) (res : Bool) (h : ℤ)
    (nO0 nO1 iw0 iw1 mw0 mw1 : ℕ) :
    List ((ℕ × ℕ) × KhCobLinComb) →
    KhVec4096 (KhNatTrie ℕ) → KhNatTrie Bool →
    KhNatTrie (Option (List KhHorizCompDesc)) →
    KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ))) →
    Option (KhVec4096 (KhNatTrie ℕ) × KhNatTrie Bool ×
            KhNatTrie (Option (List KhHorizCompDesc)) ×
            KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ))))
  | [], rv, actNs, topoC, valC => some (rv, actNs, topoC, valC)
  | ((sIdx, tIdx), lc) :: rest, rv, actNs, topoC, valC =>
      match Nat.ble (Nat.add sIdx 1) nO0 && Nat.ble (Nat.add tIdx 1) nO1 with
      | false => none
      | true =>
          match khPackLcQ4 lc with
          | none => none
          | some _ =>
              let mid0 := Nat.land (Nat.shiftRight mw0 (Nat.shiftLeft sIdx 4)) 65535
              let mid1 := Nat.land (Nat.shiftRight mw1 (Nat.shiftLeft tIdx 4)) 65535
              let tkey := Nat.lor (Nat.shiftLeft mid0 9) (Nat.lor (Nat.shiftLeft mid1 1) (match res with | true => 1 | false => 0))
              let sm0 := match res with | false => (khVec256Get hdr.smVec mid0).1 | true => (khVec256Get hdr.smVec mid0).2
              let sm1 := match res with | false => (khVec256Get hdr.smVec mid1).1 | true => (khVec256Get hdr.smVec mid1).2
              let topoStepOpt : Option (Option (List KhHorizCompDesc) × KhNatTrie (Option (List KhHorizCompDesc))) :=
                match khTrieGetFast topoC tkey with
                | some tp => some (tp, topoC)
                | none =>
                    let M0 := khVec256Get hdr.mVec mid0
                    let M1 := khVec256Get hdr.mVec mid1
                    let c01 := khCyclesOfMatchingsFast M0 M1
                    let cOut := khCyclesOfMatchingsFast sm0.mNew sm1.mNew
                    let tp := khBuildHorizTopo hdr.bPrev c01 cOut sm0 sm1 res res
                    match khStrictSetForceOpt (khReifyOpt (khReifyHead some)) topoC tkey (some tp) with
                    | some tc' => some (tp, tc')
                    | none => none
              match topoStepOpt with
              | none => none
              | some (topoOpt, topoC1) =>
                  let rfBB := khReifyList (khReifyPair (khReifyPair khReifyNat khReifyNat) khPingBigNat)
                  let rec lcLoop : KhCobLinComb → KhVec16 ℕ → ℕ →
                      KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ))) →
                      Option (KhVec16 ℕ × ℕ × KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ))))
                    | [], pksVec, pksMask, vC => some (pksVec, pksMask, vC)
                    | (mF, (pos, cn, cd)) :: lcRest, pksVec, pksMask, vC =>
                        let sc := match Nat.beq cd 1 with | true => 4 | false => match Nat.beq cd 2 with | true => 2 | false => 1
                        let mag := Nat.mul cn sc
                        let valStepOpt : Option (List ((ℕ × ℕ) × ℕ) × KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ)))) :=
                          match khTrieGet2Fast vC tkey mF with
                          | some bbList => some (bbList, vC)
                          | none =>
                              let qds := khEvalHorizTopo topoOpt mF
                              match khPackQuadsByBB qds 1 (khVec16Const 0) 0 with
                              | none => none
                              | some (bbV, bbM) =>
                                  let bbListRaw := khExtractBBVecAux 16 bbM bbV []
                                  match rfBB bbListRaw with
                                  | none => none
                                  | some bbList =>
                                      match khStrictSet2ForceOpt rfBB vC tkey mF (some bbList) with
                                      | some vC' => some (bbList, vC')
                                      | none => none
                        match valStepOpt with
                        | none => none
                        | some (bbList, vC') =>
                            let rec bbAdd : List ((ℕ × ℕ) × ℕ) → KhVec16 ℕ → ℕ → Option (KhVec16 ℕ × ℕ)
                              | [], pv, pm => some (pv, pm)
                              | ((b0, b1), w1024) :: bbRest, pv, pm =>
                                  let slot := Nat.lor (Nat.shiftLeft b0 2) b1
                                  let curP := khVec16Get pv slot
                                  let scaledW := Nat.mul mag w1024
                                  let nextP :=
                                    match pos with
                                    | true => Nat.add curP scaledW
                                    | false => Nat.sub curP scaledW
                                  match khCheckLanesIn128 nextP with
                                  | false => none
                                  | true =>
                                      let pm' := Nat.lor pm (Nat.shiftLeft 1 slot)
                                      match khVec16SetOpt khPingBigNat pv slot nextP, khReifyNat pm' with
                                      | some pv', some pmFin => bbAdd bbRest pv' pmFin
                                      | _, _ => none
                            match bbAdd bbList pksVec pksMask with
                            | none => none
                            | some (pksVec', pksMask') => lcLoop lcRest pksVec' pksMask' vC'
                  match lcLoop lc (khVec16Const khZeroLc64) 0 valC with
                  | none => none
                  | some (pksVec, pksMask, valC1) =>
                      let rec flushBB : ℕ → ℕ → KhVec4096 (KhNatTrie ℕ) → KhNatTrie Bool →
                          Option (KhVec4096 (KhNatTrie ℕ) × KhNatTrie Bool)
                        | 0, _, rvA, nsA => some (rvA, nsA)
                        | fRem + 1, pm, rvA, nsA =>
                            match Nat.beq pm 0 with
                            | true => some (rvA, nsA)
                            | false =>
                                let slot := khCtzBin 4 pm 0
                                let pmNext := Nat.sub pm (Nat.shiftLeft 1 slot)
                                match khReifyNat pmNext with
                                | none => none
                                | some pm' =>
                                    let pkVal := khVec16Get pksVec slot
                                    match Nat.beq pkVal khZeroLc64 with
                                    | true => flushBB fRem pm' rvA nsA
                                    | false =>
                                        let b0 := Nat.shiftRight slot 2
                                        let b1 := Nat.land slot 3
                                        let nsRaw := Nat.land (Nat.shiftRight iw0 (Nat.shiftLeft (Nat.lor (Nat.shiftLeft sIdx 2) b0) 4)) 65535
                                        let ntRaw := Nat.land (Nat.shiftRight iw1 (Nat.shiftLeft (Nat.lor (Nat.shiftLeft tIdx 2) b1) 4)) 65535
                                        match Nat.beq nsRaw 0 || Nat.beq ntRaw 0 with
                                        | true => flushBB fRem pm' rvA nsA
                                        | false =>
                                            match khAddEdgeRowVec rvA nsA (Nat.sub nsRaw 1) (Nat.sub ntRaw 1) pkVal with
                                            | none => none
                                            | some (rvA', nsA') => flushBB fRem pm' rvA' nsA'
                      match flushBB 16 pksMask rv actNs with
                      | none => none
                      | some (rv', actNs') =>
                          khAttachHorizResLoop hdr res h nO0 nO1 iw0 iw1 mw0 mw1 rest rv' actNs' topoC1 valC1


def khAttachSaddleLoop (hdr : KhAttachHeader5) (isEvenH : Bool) (iwF iwT mw0 : ℕ) :
    ℕ → ℕ → KhVec4096 (KhNatTrie ℕ) → KhNatTrie Bool → KhNatTrie (List ((ℕ × ℕ) × ℕ)) →
    Option (KhVec4096 (KhNatTrie ℕ) × KhNatTrie Bool × KhNatTrie (List ((ℕ × ℕ) × ℕ)))
  | 0, _, rv, actNs, sadC => some (rv, actNs, sadC)
  | rem + 1, idx, rv, actNs, sadC =>
      let mid := Nat.land (Nat.shiftRight mw0 (Nat.shiftLeft idx 4)) 65535
      let rfBB := khReifyList (khReifyPair (khReifyPair khReifyNat khReifyNat) khPingBigNat)
      let sadStepOpt : Option (List ((ℕ × ℕ) × ℕ) × KhNatTrie (List ((ℕ × ℕ) × ℕ))) :=
        match khTrieGetFast sadC mid with
        | some bbList => some (bbList, sadC)
        | none =>
            let M := khVec256Get hdr.mVec mid
            match khVec256Get hdr.smVec mid with
            | (sm0, sm1) =>
                let c01 := khCyclesOfMatchingsFast M M
                let cOut := khCyclesOfMatchingsFast sm0.mNew sm1.mNew
                let tp := khBuildHorizTopo hdr.bPrev c01 cOut sm0 sm1 false true
                let qds := khEvalHorizTopo tp 0
                match khPackQuadsByBB qds 4 (khVec16Const 0) 0 with
                | none => none
                | some (bbV, bbM) =>
                    let bbListRaw := khExtractBBVecAux 16 bbM bbV []
                    match rfBB bbListRaw with
                    | none => none
                    | some bbList =>
                        match khStrictSetForceOpt rfBB sadC mid (some bbList) with
                        | some sadC' => some (bbList, sadC')
                        | none => none
      match sadStepOpt with
      | none => none
      | some (bbList, sadC') =>
          let rec addSadBB : List ((ℕ × ℕ) × ℕ) → KhVec4096 (KhNatTrie ℕ) → KhNatTrie Bool →
              Option (KhVec4096 (KhNatTrie ℕ) × KhNatTrie Bool)
            | [], rvA, nsA => some (rvA, nsA)
            | ((b0, b1), wScaled4) :: bbRest, rvA, nsA =>
                let nsRaw := Nat.land (Nat.shiftRight iwF (Nat.shiftLeft (Nat.lor (Nat.shiftLeft idx 2) b0) 4)) 65535
                let ntRaw := Nat.land (Nat.shiftRight iwT (Nat.shiftLeft (Nat.lor (Nat.shiftLeft idx 2) b1) 4)) 65535
                match Nat.beq nsRaw 0 || Nat.beq ntRaw 0 with
                | true => addSadBB bbRest rvA nsA
                | false =>
                    let pkVal :=
                      match isEvenH with
                      | true => Nat.add khZeroLc64 wScaled4
                      | false => Nat.sub khZeroLc64 wScaled4
                    match khCheckLanesIn128 pkVal with
                    | false => none
                    | true =>
                        match khAddEdgeRowVec rvA nsA (Nat.sub nsRaw 1) (Nat.sub ntRaw 1) pkVal with
                        | none => none
                        | some (rvA', nsA') => addSadBB bbRest rvA' nsA'
          match addSadBB bbList rv actNs, khReifyNat (Nat.add idx 1) with
          | some (rv', actNs'), some idx' => khAttachSaddleLoop hdr isEvenH iwF iwT mw0 rem idx' rv' actNs' sadC'
          | _, _ => none


abbrev KhAttachCaches :=
  KhNatTrie (Option (List KhHorizCompDesc)) ×
  KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ))) ×
  KhNatTrie (List ((ℕ × ℕ) × ℕ))


def khFastAttachDiffCached5 (T : KhTangleComplex) (hdr : KhAttachHeader5)
    (c : Crossing) (win : Option (ℤ × ℤ)) (nh : ℤ) (caches : KhAttachCaches) :
    List ((ℕ × ℕ) × KhCobLinComb) × KhAttachCaches :=
  match caches with
  | (topoC0, valC0, sadC0) =>
      let h_t := Int.sub nh hdr.h1
      let h_f := Int.sub nh hdr.h0
      let iwT_ht := ((khTrieGetFast hdr.idxWordsTrie (khEncodeInt h_t)).getD (0, 0)).2
      let iwT_ht1 := ((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.add h_t 1))).getD (0, 0)).2
      let step1Opt :
          Option (KhVec4096 (KhNatTrie ℕ) × KhNatTrie Bool ×
                  KhNatTrie (Option (List KhHorizCompDesc)) ×
                  KhNatTrie (KhNatTrie (List ((ℕ × ℕ) × ℕ)))) :=
        match Nat.beq iwT_ht 0 || Nat.beq iwT_ht1 0 with
        | true => some (khVec4096Const .empty, .empty, topoC0, valC0)
        | false =>
            match (khTrieGetFast hdr.midWordsTrie (khEncodeInt h_t)).getD (0, 0),
                  (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.add h_t 1))).getD (0, 0) with
            | (nO0, mw0), (nO1, mw1) =>
                khAttachHorizResLoop hdr true h_t nO0 nO1 iwT_ht iwT_ht1 mw0 mw1
                  (khGetDiff T h_t) (khVec4096Const .empty) .empty topoC0 valC0
      match step1Opt with
      | none => (khGetDiff (khAttachUnreducedStep T c win) nh, caches)
      | some (rv1, actNs1, topoC1, valC1) =>
          match (khTrieGetFast hdr.idxWordsTrie (khEncodeInt h_f)).getD (0, 0) with
          | (iwF_hf, iwT_hf) =>
              let iwF_hf1 := ((khTrieGetFast hdr.idxWordsTrie (khEncodeInt (Int.add h_f 1))).getD (0, 0)).1
              let step2Opt :=
                match Nat.beq iwF_hf 0 || Nat.beq iwF_hf1 0 with
                | true => some (rv1, actNs1, topoC1, valC1)
                | false =>
                    match (khTrieGetFast hdr.midWordsTrie (khEncodeInt h_f)).getD (0, 0),
                          (khTrieGetFast hdr.midWordsTrie (khEncodeInt (Int.add h_f 1))).getD (0, 0) with
                    | (nO0, mw0), (nO1, mw1) =>
                        khAttachHorizResLoop hdr false h_f nO0 nO1 iwF_hf iwF_hf1 mw0 mw1
                          (khGetDiff T h_f) rv1 actNs1 topoC1 valC1
              match step2Opt with
              | none => (khGetDiff (khAttachUnreducedStep T c win) nh, (topoC1, valC1, sadC0))
              | some (rv2, actNs2, topoC2, valC2) =>
                  let step3Opt :=
                    match Nat.beq iwF_hf 0 || Nat.beq iwT_hf 0 with
                    | true => some (rv2, actNs2, sadC0)
                    | false =>
                        match (khTrieGetFast hdr.midWordsTrie (khEncodeInt h_f)).getD (0, 0) with
                        | (nO_hf, mw_hf) =>
                            khAttachSaddleLoop hdr (khIntEven h_f) iwF_hf iwT_hf mw_hf nO_hf 0 rv2 actNs2 sadC0
                  match step3Opt with
                  | none => (khGetDiff (khAttachUnreducedStep T c win) nh, (topoC2, valC2, sadC0))
                  | some (rv3, actNs3, sadC3) =>
                      let rawD := (khTrieToList actNs3).flatMap (fun p =>
                        let ns := p.1
                        (khTrieToList (khVec4096Get rv3 ns)).filterMap (fun q =>
                          match q with
                          | (nt, pk) =>
                              let lc := khUnpackLcQ4 pk
                              match lc.isEmpty with
                              | true => none
                              | false => some ((ns, nt), lc)))
                      let rfEdge := khReifyPair (khReifyPair khReifyNat khReifyNat) (khReifyList some)
                      ((khReifyList rfEdge rawD).getD rawD, (topoC2, valC2, sadC3))


def khFastAttachDiffDeg5 (T : KhTangleComplex) (hdr : KhAttachHeader5)
    (c : Crossing) (win : Option (ℤ × ℤ)) (nh : ℤ) : List ((ℕ × ℕ) × KhCobLinComb) :=
  (khFastAttachDiffCached5 T hdr c win nh (.empty, .empty, .empty)).1


def khFastAttach5 (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)) : KhTangleComplex :=
  match khBuildAttachHeader5 T c win with
  | none => khAttachUnreducedStep T c win
  | some hdr =>
      let degs := hdr.sortedObjs.map (fun p =>
        match p with
        | (nh, oList) => KhTangleDeg.mk nh oList (khFastAttachDiffDeg5 T hdr c win nh))
      { frontier := hdr.bNew, degs := degs }


def khFastAttachAll5 (T : KhTangleComplex) (c : Crossing) (win : Option (ℤ × ℤ)) : KhTangleComplex :=
  match khBuildAttachHeader5 T c win with
  | none => khAttachUnreducedStep T c win
  | some hdr =>
      let rec loop : List (ℤ × List (KhMatching × ℤ)) → KhAttachCaches → List KhTangleDeg → List KhTangleDeg
        | [], _, acc => acc.reverse
        | (nh, oList) :: rest, caches, acc =>
            match khFastAttachDiffCached5 T hdr c win nh caches with
            | (dList, caches') =>
                match khReifyDegShallow (KhTangleDeg.mk nh oList dList) with
                | some d' => loop rest caches' (d' :: acc)
                | none => loop rest caches' (KhTangleDeg.mk nh oList dList :: acc)
      { frontier := hdr.bNew, degs := loop hdr.sortedObjs (.empty, .empty, .empty) [] }

