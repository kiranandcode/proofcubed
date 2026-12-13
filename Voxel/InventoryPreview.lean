import Voxel.Avatar
import Voxel.NativeCanvas

namespace Voxel.InventoryPreview
open Geometry Native

def center (width : Float) := (width-206)/2+67

def angles (width x y : Float) : Float × Float :=
  ((((center width-x)/40).atan*20), (((27-y)/40).atan*20))

def mesh (width x y : Float) (block : Option Block) (sprite : Option SpriteModel)
    (armour : Array Crafting.Stack := #[]) : ByteArray :=
  let (bodyYaw,pitch) := angles width x y
  Avatar.mesh ⟨0,0,0⟩ bodyYaw pitch 0 0 block sprite false bodyYaw (armour := armour)

def frame (v : Canvas) (y : Float) : ByteArray :=
  let pitch := (((27-y)/40).atan*20)*0.017453292519943295
  let xScale := 2*36/v.w
  let yScale := 2*36/v.h
  let origin := v.pos (center v.w) 83
  let matrix := #[xScale,0,0,origin.x,
                  0,yScale*pitch.cos,yScale*pitch.sin,origin.y,
                  0,0.15*pitch.sin,-0.15*pitch.cos,0.5,0,0,0,1]
  matrixBytes matrix

end Voxel.InventoryPreview
