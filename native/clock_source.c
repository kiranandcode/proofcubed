#include "clock.h"
#include <SDL3/SDL_timer.h>

uint64_t voxel_ticks_ns(void) {
    return SDL_GetTicksNS();
}
