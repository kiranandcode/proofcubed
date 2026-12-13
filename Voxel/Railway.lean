import Voxel.CartFluid
import Voxel.CartLiving
import Voxel.CartDrops
import Voxel.RailLogic
import Voxel.Survival
import Voxel.FirstPerson
import Voxel.Reachability

namespace Voxel.Railway
open Rails

def selected (s : Session) : Bool :=
  let n := (Workbench.hotbarStack s).name
  n == railItem || n == poweredItem || n == detectorItem || isCartItem n

private def near (t : Layout) (a b : Cart) : Bool :=
  let (x,z) := a.xy t
  let (u,v) := b.xy t
  (a.height t-b.height t).natAbs < 700 && (x-u).natAbs < 900 && (z-v).natAbs < 900

def aimed (s : Session) (yaw pitch : Int) : Option (Nat × Rat) := Id.run do
  let mut best : Option (Nat × Rat) := none
  for i in [:s.carts.size] do
    let c := s.carts[i]!
    let (x,z) := c.xy s.rails
    let y := c.height s.rails
    if let some d := Sight.hitBox s.game.world (Survival.body s).eye yaw pitch 4000
        (x-450,y,z-450) (x+450,y+650,z+450) then
      if best.all (fun old => d < old.2) then best := some (i,d)
  return best

private def attach (s : Session) (c : Cart) : Session :=
  let b := c.seat s.rails
  {s with body := some b, player := if canStand s.game.world b.cell then b.cell else s.player}

def dismount (s : Session) : Session := Id.run do
  let some idx := s.ridingCart | return s
  let some c := s.carts[idx]? | return {s with ridingCart := none}
  let height := c.height s.rails
  let nearest := (height+500)/1000
  let rider := c.seat s.rails
  for y in [nearest,nearest-1,nearest+1] do
    if (y*1000-height).natAbs > 1000 then continue
    for dir in [Dir.east,.west,.south,.north] do
      let p := dir.move {c.cell with y}
      let b := Physics.spawn p
      if canStand s.game.world p && Physics.canOccupy s.game.world b &&
          Sight.clear s.game.world (rider.x,rider.y+750,rider.z) (b.x,b.y+750,b.z) then
        return {s with ridingCart := none,player := p,body := some b,message := "Dismounted."}
  return {s with message := "No clear footing beside the cart."}

def aimedRailHit (s : Session) (yaw pitch : Int) : Option (Pos × Rat) := Id.run do
  if s.rails.cells.isEmpty then return none
  let (x,y,z) := (Survival.body s).eye
  let (dx,dy,dz) := Sight.rayDelta yaw pitch Sight.blockReachMm
  let x0 := (min x (x+dx))/1000
  let z0 := (min z (z+dz))/1000
  let y0 := (min y (y+dy))/1000-1
  let mut best : Option (Pos × Rat) := none
  for i in [:(max x (x+dx)/1000-x0+1).toNat] do
    for j in [:(max z (z+dz)/1000-z0+1).toNat] do
      for k in [:(max y (y+dy)/1000-y0+1).toNat] do
        let p : Pos := ⟨x0+i,y0+k,z0+j⟩
        if !s.rails.has p then continue
        let (a,b) := ((gradeUp s.rails p).map Dir.delta).getD (0,0)
        let u := p.x*1000
        let v := p.z*1000
        let base := (p.y + (if a < 0 || b < 0 then 1 else 0))*1000
        let sheared := y-a*(x-u)-b*(z-v)
        if let some f := Sight.boxEntry (x,sheared,z) (dx,dy-a*dx-b*dz,dz)
            (u,base,v) (u+1000,base+45,v+1000) then
          if best.all (fun old => f < old.2) && Sight.clear s.game.world (x,y,z) (x+dx,y+dy,z+dz) f then
            best := some (p,f)
  return best

def aimedRail (s : Session) (yaw pitch : Int) : Option Pos := (aimedRailHit s yaw pitch).map Prod.fst

def useEngine (s : Session) (i : Nat) (cart : Cart) (e : FurnaceCart.Engine) : Session := Id.run do
  let stack := Workbench.hotbarStack s
  let coal := stack.count > 0 && (stack.name == "default:coal_lump" || stack.name == "overworld:charcoal")
  let m := CartMotion.state s.rails cart
  let b := Survival.body s
  let e := FurnaceCart.interact e coal (m.x-b.x.toInt64.toFloat/1000) (m.z-b.z.toInt64.toFloat/1000)
  let next := if coal then Workbench.consumeSelected s else s
  return {next with carts := next.carts.set! i {cart with engine := some e}}

def placeTrack (t : Layout) (board : Redstone.Circuit) (p : Pos) (d : Dir) (name : String) : Layout := Id.run do
  let boost := name == poweredItem
  let detector := name == detectorItem
  let power := RailPower.direct board p
  if t.powerBytes.isEmpty then
    return if detector then RailLogic.placeDetector t p d else RailLogic.place t p d boost power
  let mut rails := (t.put p d boost).setShape p 0
  if boost then rails := {rails with powerBytes := rails.powerBytes.insert (key p)}
  if detector then rails := {rails with detectors := rails.detectors.insert (key p)}
  let shape := RailLogic.chosen rails p power
  rails := RailPower.blockChanged (rails.setShape p shape) board p
  for endpoint in RailLogic.links p shape do
    if let some q := RailLogic.find rails endpoint then
      if RailLogic.accepts rails q p then
        rails := RailPower.blockChanged (RailLogic.bend rails q p) board q
  if !boost && !detector then rails := RailLogic.note rails p power
  return RailPower.blockChanged rails board p

def useAim (s : Session) (yaw pitch : Int) : Session := Id.run do
  if s.health == 0 || s.ridingBoat.isSome then return s
  if s.ridingCart.isSome then return dismount s
  if let some (i,_) := aimed s yaw pitch then
    let cart := s.carts[i]!
    if let some e := cart.engine then
      return useEngine s i cart e
    if cart.cargo.isSome then
      return {s with openCart := some i,openChest := none, chestOwners := none,openBench := none,openFurnace := none,message := "Minecart"}
    if fits s.rails s.game.world cart then
      return {attach {s with carts := s.carts.set! i {cart with passenger := none}} cart with ridingCart := some i, message := "W/S drive. Right-click to dismount."}
    return {s with message := "No room above this cart."}
  let name := (Workbench.hotbarStack s).name
  let floorTarget := fun _ : Unit => (crosshairFrom s.game.world (Survival.body s).eye yaw pitch).map Prod.snd
  let picked := if isCartItem name then (aimedRail s yaw pitch).orElse floorTarget else floorTarget ()
  let some p := picked
    | return {s with message := "Aim at a rail or the top of a solid block."}
  let dir := Dir.ofYaw yaw
  if !support s.game.world p then return {s with message := "Rails need a solid floor."}
  let soil := {p with y := p.y-1}
  if s.hasSapling soil || (s.circuit.at? soil).isSome || s.crops.any (fun c => c.1 == soil) then return s
  if (name == railItem || name == poweredItem || name == detectorItem) && !s.hasTorch p && !(s.rails.has p) then
    return {Workbench.consumeSelected s with
      rails := placeTrack s.rails s.circuit p dir name,
      railRevision := s.railRevision+1,
      message := "Placed rail."}
  if isCartItem name && s.rails.has p then
    let pair := ports s.rails p

    let cross : Dir := if dir == .north || dir == .south then .east else .south
    let out := ([dir,cross,cross.opposite,dir.opposite].find? (hasPort pair)).getD pair.1
    let c : Cart := {
      cell := p, entry := other pair out, earlierMobs := some (CartLiving.presentMobs s),
      cargo := if name == chestCartItem then some Chests.blank else none,
      engine := if name == furnaceCartItem then some {rng := JavaRandom.seed (hash (s.worldTime,p.x,p.y,p.z,s.carts.size)).toNat} else none}
    if fits s.rails s.game.world c && !s.carts.any (near s.rails c) && !s.boats.any (cartMeetsBoat s.rails c) then
      return {Workbench.consumeSelected s with carts := s.carts.push c,message := "Placed minecart."}
  return s

def wreckDrops (drops : Array Drops.Item) (c : Cart) (m : CartKinematics)
    (clock i : Nat) := match c.cargo with
  | none => if c.engine.isSome then
      CartDrops.components (m.x,m.y,m.z) (hash (clock,i)).toNat 0 cartItem "default:furnace" drops
    else Drops.spawn drops c.cell cartItem
  | some cells =>
    let seed := (hash (clock,i,c.cell.x,c.cell.y,c.cell.z,drops.size)).toNat
    let spilled := CartDrops.spill (m.x,m.y,m.z) seed cells drops
    CartDrops.components (m.x,m.y,m.z) (seed ^^^ 0x73a871) (spilled.size-drops.size) cartItem "default:chest" spilled

private abbrev erasedIndex (removed : Nat) (target : Option Nat) :=
  target.bind fun n => if n == removed then none else some (if n > removed then n-1 else n)

def recoverCart (s : Session) (i : Nat) : Session := Id.run do
  if s.health == 0 || s.ridingCart.isSome || s.ridingBoat.isSome then return s
  let some c := s.carts[i]? | return s
  if let some damage := VehicleDamage.strike c.damage (Workbench.hotbarStack s).name then
    return {s with carts := s.carts.setIfInBounds i {c with damage},message := "Minecart damaged."}
  let drops := wreckDrops s.drops c (CartMotion.state s.rails c) s.worldTime i
  let opened := erasedIndex i s.openCart
  return {s with carts := s.carts.eraseIdxIfInBounds i, drops,openCart := opened,message := "Recovered minecart."}

private def removed (t : Layout) (board : Redstone.Circuit) (p : Pos) : Layout × Redstone.Circuit := Id.run do
  let erased := t.erase p
  let next := if t.detectorActive p then DetectorRail.syncPower erased board else board
  let rails := RailPower.blockChanged (RailPower.circuitChanged erased board next) next p
  return (rails,next)

def recoverRail (s : Session) (p : Pos) : Session :=
  if s.health == 0 || !s.rails.has p then s
  else
    let (rails,circuit) := removed s.rails s.circuit p
    {s with carts := s.carts.map (fun c => if c.cell == p && c.freeMotion.isNone then CartMotion.release s.rails c else c),
               rails,circuit,
               railRevision := s.railRevision+1,
               drops := Drops.spawn s.drops p (s.rails.itemAt p), message := "Recovered rail."}

def breakAim (s : Session) (yaw pitch : Int) : Option Session := do
  if s.health == 0 || s.ridingCart.isSome || s.ridingBoat.isSome then none else
    if let some (i,_) := aimed s yaw pitch then return recoverCart s i
    else return recoverRail s (← aimedRail s yaw pitch)

private structure Fleet where
  rails : Layout
  carts : Array Cart
  rider : Option Nat
  opened : Option Nat
  living : Session
  drops : Array Drops.Item
  revision : Nat
  circuit : Redstone.Circuit

private def updated (s : Session) (i : Physics.Input) (previous : Option Session) : Fleet := Id.run do
  let mut rails := s.rails
  let mut drops := s.drops
  let mut rev := s.railRevision
  let mut board := s.circuit
  let stamp := (s.game.mined,s.game.placed,s.waterRevision)
  if s.railChecked != some stamp then
    for (k,_) in s.rails.cells do
      let p := pos k
      let highSupported := (gradeUp s.rails p).all fun up => normalCube (s.game.world.get (up.move p))
      if !support s.game.world p || !highSupported then
        let (next,circuit) := removed rails board p
        rails := next
        board := circuit
        drops := Drops.spawn drops p (s.rails.itemAt p)
        rev := rev+1

  let (switched,signal) := rails.cells.fold (fun (r,changed) k _ =>
    let power := RailPower.direct board (pos k)
    (RailLogic.observe r (pos k) power,changed || (!r.straightOnly (pos k) && r.charged.contains k != power))) (rails,false)
  if signal then rev := rev+1
  rails := switched
  let seeded := (CartLiving.seat s false).carts
  let mut carts := if rev == s.railRevision then seeded else seeded.map fun c =>
    if c.freeMotion.isNone && s.rails.has c.cell && !rails.has c.cell then CartMotion.release s.rails c else c
  let mut rider := none
  let pulse := RailPower.pulse s.worldTime
  let mut removed := 0
  let mut opened := s.openCart
  let present := if carts.isEmpty then #[] else CartLiving.presentMobs s
  let earlierPresent := if carts.isEmpty then #[] else (previous.map CartLiving.presentMobs).getD present
  let mut pending : Array CartLiving.Actor := if pulse && !carts.isEmpty then #[none] ++ present.map some else #[]
  let mut living := {s with cartExhaust := #[]}
  let mut currentRider := s.ridingCart
  for original in [:carts.size] do
    let j := original-removed
    let old := carts[j]!
    let earlier := old.earlierMobs.getD earlierPresent
    let c := {old with earlierMobs := some (earlier.filter (fun id => present.contains id && earlierPresent.contains id))}
    carts := carts.set! j c

    let (now,later) := pending.partition (CartLiving.beforeCart c)
    let now := now.filter fun who => !who.any (Rails.carrying carts)
    if !now.isEmpty then
      living := CartLiving.visit {living with carts,rails,ridingCart := currentRider} now
      carts := living.carts
    pending := later
    let c := carts[j]!
    let mounted := c.rideable && s.health > 0 && s.ridingCart == some original && Physics.canOccupy s.game.world (c.seat s.rails)
    let initial := CartMotion.state rails c
    let mut next := c
    let mut box := none
    if pulse then
      let peers := (carts.eraseIdx! j).map (CartMotion.state rails)
      let (cart,hull) := CartMotion.tickWithContact rails board s.game.world peers c (mounted || c.passenger.isSome)
        (if mounted then i.forward else 0) (CartLiving.hulls {living with carts,rails,ridingCart := currentRider} j previous pending)
      next := cart
      box := some hull
    else if c.freeMotion.isNone && !rails.has c.cell then
      next := CartMotion.release s.rails c
    if s.boats.any (cartMeetsBoat rails next) || (mounted && !Physics.canOccupy s.game.world (next.seat rails)) then
      box := some initial
      next := {c with speed := 0, betaMotion := c.betaMotion.map fun m => {m with vx := 0,vz := 0},
                      freeMotion := c.freeMotion.map fun m => {m with vx := 0,vz := 0}}
    if pulse && FurnaceCart.burned c.engine next.engine then
      let m := CartMotion.state rails next
      let salt := (hash (s.worldTime,original,next.engine.map (·.rng))).toNat
      living := {living with cartExhaust := living.cartExhaust.push ⟨m.x,m.y+0.8,m.z,salt⟩}
    carts := carts.set! j next
    if !rails.detectors.isEmpty then
      if let some hull := box then
        let boxes := (carts.map (CartMotion.state rails)).set! j hull
        let now := DetectorRail.entityClock s.worldTime
        let u := DetectorRail.moved ⟨rails,board,#[]⟩ hull now boxes
        if !u.events.isEmpty then rev := rev+1
        rails := u.rails
        board := u.circuit
    if pulse then
      let hull := box.getD initial
      match CartFluid.contact next.damage s.game.world hull with
      | none =>
        if mounted then living := CartLiving.eject living #[(none,hull)]
        if let some mob := c.passenger then living := CartLiving.eject living #[(some mob,hull)]
        drops := if !next.rideable then wreckDrops drops next hull s.worldTime original else
          CartDrops.rideable (hull.x,hull.y,hull.z) (hash (s.worldTime,original)).toNat cartItem drops
        carts := carts.eraseIdx! j
        currentRider := erasedIndex j currentRider
        opened := erasedIndex j opened
        removed := removed+1
        continue
      | some damage =>
        carts := carts.set! j {next with damage}
        carts := CartMotion.collide rails carts j initial.x
        if let some id := carts[j]!.passenger then

          living := CartLiving.visit {living with carts,rails,ridingCart := currentRider} #[some id]
          carts := living.carts
          living := CartLiving.seatPassenger living carts[j]!
          pending := pending.filter (· != some id)
    if mounted then rider := some j

  pending := pending.filter fun who => !who.any (Rails.carrying carts)
  if !pending.isEmpty then
    living := CartLiving.visit {living with carts,rails,ridingCart := rider} pending
    carts := living.carts

  if !rails.detectorTicks.isEmpty && (s.worldTime%5 == 0 || s.worldTime%5 == 3) then
    let u := DetectorRail.scheduled ⟨rails,board,#[]⟩ (DetectorRail.blockClock s.worldTime) (carts.map (CartMotion.state rails))
    if u.events.any (fun e => match e with | .metadata .. => true | _ => false) then rev := rev+1
    rails := u.rails
    board := u.circuit
  return ⟨rails,carts,rider,opened,living,drops,rev,board⟩

private def movement (s : Session) (i : Physics.Input) (previous : Option Session) : Session :=
  let f := updated s i previous
  let boarded := {s with
    cartExhaust := f.living.cartExhaust,body := f.living.body,pigs := f.living.pigs,cows := f.living.cows,sheep := f.living.sheep,
    creatures := f.living.creatures,ranged := f.living.ranged,spider := f.living.spider,residents := f.living.residents,
    rails := f.rails,circuit := f.circuit,carts := f.carts,ridingCart := f.rider, openCart := f.opened, drops := f.drops,
    railRevision := f.revision,railChecked := some (s.game.mined,s.game.placed,s.waterRevision)}
  match f.rider.bind (fun n => f.carts[n]?) with
  | none => boarded
  | some c => attach boarded c

private theorem movement_safe (s : Session) (i : Physics.Input) (previous : Option Session) (hs : s.WellFormed) :
    (movement s i previous).WellFormed := by
  unfold movement
  dsimp only
  split
  · exact ⟨hs.addressed,hs.standing,hs.slotValid,hs.aimMin,hs.aimMax⟩
  · refine ⟨hs.addressed, ?_,hs.slotValid,hs.aimMin,hs.aimMax⟩
    simp only [attach]
    split
    · assumption
    · exact hs.standing

private def journey (old s : Session) : Session :=
  let b := Survival.body s
  let a := Survival.body old
  let dx := b.x-a.x; let dy := b.y-a.y; let dz := b.z-a.z
  if s.ridingCart.isNone then {s with railOrigin := none}
  else if dx*dx+dy*dy+dz*dz < 25 then s else
    let (x,y,z) := b.eye
    let here : Pos := ⟨x/1000,y/1000,z/1000⟩
    match old.railOrigin with
    | none => {s with railOrigin := some here}
    | some start => if Milestones.kilometer start here then
        {s with earned := Milestones.record s.earned .rideKilometer} else s

def step (s : Session) (i : Physics.Input) (previous : Option Session := none) : Session := journey s (movement s i previous)

theorem step_safe (s : Session) (i : Physics.Input) (hs : s.WellFormed) (previous : Option Session := none) :
    (step s i previous).WellFormed := by
  have h := movement_safe _ i previous hs
  unfold step journey
  dsimp only
  repeat' split
  all_goals exact ⟨h.addressed,h.standing,h.slotValid,h.aimMin,h.aimMax⟩

end Voxel.Railway
