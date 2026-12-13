#include "lean/lean.h"

#include "clock.h"

LEAN_EXPORT lean_obj_res lean_voxel_ticks_ns() {
  return lean_io_result_mk_ok(lean_box_uint64((uint64_t)voxel_ticks_ns()));
}
