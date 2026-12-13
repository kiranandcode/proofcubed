#include <SDL3/SDL.h>
#include <lean/lean.h>
#include <stdint.h>
#include <string.h>

#if defined(__APPLE__)
#include <stdlib.h>

__attribute__((constructor)) static void use_cocoa_main_thread(void) {
    setenv("LEAN_MAIN_USE_THREAD", "0", 1);
}

static const char metal_source[] =
    "#include <metal_stdlib>\nusing namespace metal;\n"
    "struct Input { float3 p [[attribute(0)]]; float2 uv [[attribute(1)]]; float shade [[attribute(2)]]; };\n"
    "struct Varying { float4 p [[position]]; float2 uv; float shade; float depth; float3 mapPosition; };\n"
    "vertex Varying voxel_vert(Input v [[stage_in]], constant float4x4 &mvp [[buffer(0)]]) {\n"
    "    float4 p = mvp * float4(v.p, 1.0); return {p, v.uv, v.shade, p.w, v.p}; }\n"
    "struct Lighting { float4 ambient; float4 horizon; float4 zenith; float4 water; };\n"

    "float3 liquidPattern(float2 flow, int side, float3 pos, float time) {\n"
    "    int plane = side % 4;\n"
    "    bool wall = plane == 1 || plane == 2;\n"
    "    float strength = length(flow);\n"
    "    bool moving = strength > 0.035f || side >= 4;\n"
    "    float2 stream;\n"
    "    if (wall) {\n"
    "        float across = plane == 1 ? pos.z : pos.x;\n"
    "        stream = float2(across*1.5f,-pos.y*0.875f);\n"
    "        if (moving) stream.y -= time*(side >= 4 ? 1.50f : 0.75f);\n"
    "    } else if (strength > 0.035f) {\n"
    "        float2 dir = flow/strength;\n"
    "        stream = float2(dot(pos.xz,float2(-dir.y,dir.x))*1.5f,dot(pos.xz,dir)*0.75f-time*0.625f);\n"
    "    } else {\n"
    "        stream = pos.xz + 0.045f*float2(sin(6.283185f*(pos.z/4.0f+time/8.0f)),cos(6.283185f*(pos.x/4.0f-time/8.0f)));\n"
    "    }\n"
    "    float2 pixel = floor(fract(stream)*16.0f);\n"
    "    float2 grid = pixel/16.0f;\n"
    "    float ridge = cos(6.283185f*(grid.x + 0.16f*sin(6.283185f*grid.y)));\n"
    "    float glint = smoothstep(0.58f,0.96f,ridge)*smoothstep(-0.28f,0.70f,cos(6.283185f*(grid.y-grid.x*0.5f)));\n"
    "    float row = wall ? 16.0f : 0.0f;\n"
    "    return float3((144.5f+pixel.x)/256.0f,(row+0.5f+pixel.y)/256.0f,glint*(moving ? 1.0f : 0.2f));\n"
    "}\n"
    "float2 lightCell(texture2d<float> tex, int3 p) {\n"
    "    p += int3(32,16,32); if(any(p<int3(0)) || any(p>=int3(80,40,80))) return float2(15,0);\n"
    "    uint i=uint((p.z*40+p.y)*80+p.x); int value=int(round(tex.read(uint2(i%256,i/256)).r*255.0f));\n"
    "    return float2(float(value/16),float(value%16)); }\n"
    "float3 localLight(texture2d<float> tex, float3 pos, constant Lighting &l) {\n"
    "    float2 v=max(lightCell(tex,int3(floor(pos+0.001f))),lightCell(tex,int3(floor(pos-0.001f))));\n"
    "    float x=max(v.x-l.horizon.w,v.y)/15.0f; return l.ambient.rgb*(0.05f+0.95f*x/(4.0f-3.0f*x)); }\n"
    "fragment float4 voxel_frag(Varying v [[stage_in]], texture2d<float> atlas [[texture(0)]], texture2d<float> lightMap [[texture(1)]], sampler s [[sampler(0)]], constant Lighting &l [[buffer(0)]]) {\n"
    "    float2 atlasScale=float2(1.0f,256.0f/float(atlas.get_height()));\n"
    "    if(l.ambient.w == 2.0f) { float alt=l.zenith.w+(0.5f-v.uv.y)*1.3f; return float4(mix(l.horizon.rgb,l.zenith.rgb,smoothstep(-0.12f,0.92f,alt)),1.0f); }\n"
    "    float4 t; float shade=v.shade;\n"
    "    if(l.ambient.w == 3.0f) {\n"
    "        int side=int(v.shade+0.5f);\n"
    "        float3 pattern=liquidPattern(v.uv,side,v.mapPosition,l.water.x);\n"
    "        t=atlas.sample(s,pattern.xy*atlasScale); t.rgb+=float3(0.11f,0.19f,0.24f)*pattern.z;\n"
    "        if(side%4==0 && l.water.y>v.mapPosition.y) { float g=1.0f-clamp((l.water.y-v.mapPosition.y)/max(v.depth,0.01f),0.0f,1.0f); t.rgb=mix(t.rgb,l.horizon.rgb,0.42f*g*g); t.a+=0.20f*g*g; }\n"
    "        shade=1.0f;\n"
    "    } else {\n"
    "        t=atlas.sample(s,v.uv*atlasScale); if(t.a<0.01f) discard_fragment();\n"
    "        float2 pixel=floor(v.uv*256.0f);\n"
    "        if(l.ambient.w==0.0f && pixel.x>=240.0f && pixel.y>=192.0f && pixel.y<208.0f) {\n"
    "            float2 p=fmod(pixel,16.0f)*0.3926991f; float time=floor(l.water.x*10.0f)*0.1f;\n"
    "            float heat=0.5f+0.25f*sin(p.x+sin(p.y+time)+time)+0.25f*cos(p.y*2.0f+cos(p.x-time));\n"
    "            float3 lava=float3(1.0f,0.18f+0.79f*heat*heat,0.025f+0.37f*pow(heat,5.0f));\n"
    "            return float4(mix(lava,l.horizon.rgb,clamp((v.depth-l.water.z)/l.water.w,0.0f,1.0f)),1.0f); }\n"
    "        if(l.ambient.w==5.0f) { int side=int(v.shade+0.5f); return float4(t.rgb*(side<4 ? l.horizon[side] : l.zenith[side-4]),t.a); }\n"
    "        if(l.ambient.w==1.0f) return float4(t.rgb*shade,t.a);\n"
    "    }\n"
    "    float fog=clamp((v.depth-l.water.z)/l.water.w,0.0f,1.0f);\n"
    "    return float4(mix(t.rgb*shade*(l.ambient.w==4.0f ? l.ambient.rgb : localLight(lightMap,v.mapPosition,l)),l.horizon.rgb,fog),t.a);\n"
    "}\n";
#else
#include "shaders/vert.inc"
#include "shaders/frag.inc"
#endif

typedef struct {
    SDL_GPUBuffer *vertices;
    SDL_GPUTransferBuffer *upload;
    Uint32 capacity, count;
} Mesh;

static struct {
    SDL_Window *window;
    SDL_GPUDevice *gpu;
    SDL_GPUTexture *atlas, *lightmap, *depth;
    SDL_GPUSampler *sampler;
    SDL_GPUGraphicsPipeline *world, *hud, *liquid, *cloud_depth, *hurt;
    SDL_GPUTextureFormat depth_format;
    Uint32 width, height;
    Mesh mesh, water, overlay, sky, actors, clouds, wield;
    bool claimed, menu, restore_capture, ignore_capture_click;
    uint64_t *menu_events;
    size_t event_capacity, event_count, event_index;
    unsigned hotbar;
    float menu_x, menu_y;
    int scroll;
    bool punch_pressed, toss, toss_all, interact_shift, change_camera, notebook;
    SDL_Keymod modifiers;
    SDL_AudioDeviceID audio_device;
    SDL_AudioStream *voices[32];
    unsigned next_voice;
} game;

static const float identity[16] = {1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1};

static lean_obj_res ok(void) { return lean_io_result_mk_ok(lean_box(0)); }
static lean_obj_res error(const char *message) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(message)));
}
static lean_obj_res sdl_error(void) { return error(SDL_GetError()); }

static void free_mesh(Mesh *m) {
    if (m->vertices) SDL_ReleaseGPUBuffer(game.gpu, m->vertices);
    if (m->upload) SDL_ReleaseGPUTransferBuffer(game.gpu, m->upload);
    *m = (Mesh){0};
}

static void shutdown_gpu(void) {
    if (game.gpu) {
        SDL_WaitForGPUIdle(game.gpu);
        free_mesh(&game.mesh);
        free_mesh(&game.water);
        free_mesh(&game.overlay);
        free_mesh(&game.sky);
        free_mesh(&game.clouds);
        free_mesh(&game.actors);
        free_mesh(&game.wield);
        if (game.atlas) SDL_ReleaseGPUTexture(game.gpu, game.atlas);
        if (game.depth) SDL_ReleaseGPUTexture(game.gpu, game.depth);
        if (game.lightmap) SDL_ReleaseGPUTexture(game.gpu, game.lightmap);
        if (game.sampler) SDL_ReleaseGPUSampler(game.gpu, game.sampler);
        if (game.cloud_depth) SDL_ReleaseGPUGraphicsPipeline(game.gpu, game.cloud_depth);
        if (game.hurt) SDL_ReleaseGPUGraphicsPipeline(game.gpu, game.hurt);
        if (game.world) SDL_ReleaseGPUGraphicsPipeline(game.gpu, game.world);
        if (game.hud) SDL_ReleaseGPUGraphicsPipeline(game.gpu, game.hud);
        if (game.liquid) SDL_ReleaseGPUGraphicsPipeline(game.gpu, game.liquid);
        if (game.claimed) SDL_ReleaseWindowFromGPUDevice(game.gpu, game.window);
        SDL_DestroyGPUDevice(game.gpu);
    }
    for (size_t i = 0; i < SDL_arraysize(game.voices); ++i)
        if (game.voices[i]) SDL_DestroyAudioStream(game.voices[i]);
    if (game.audio_device) SDL_CloseAudioDevice(game.audio_device);
    SDL_free(game.menu_events);
    if (game.window) SDL_DestroyWindow(game.window);
    SDL_Quit();
    SDL_zero(game);
}

static SDL_GPUShader *shader(bool vert) {
    SDL_GPUShaderCreateInfo info = {
        .stage = vert ? SDL_GPU_SHADERSTAGE_VERTEX : SDL_GPU_SHADERSTAGE_FRAGMENT,
        .num_uniform_buffers = 1, .num_samplers = vert ? 0 : 2
    };
#if defined(__APPLE__)
    info.code = (const Uint8 *)metal_source;
    info.code_size = sizeof(metal_source) - 1;
    info.entrypoint = vert ? "voxel_vert" : "voxel_frag";
    info.format = SDL_GPU_SHADERFORMAT_MSL;
#else
    info.code = (const Uint8 *)(vert ? voxel_vert : voxel_frag);
    info.code_size = vert ? sizeof(voxel_vert) : sizeof(voxel_frag);
    info.entrypoint = "main";
    info.format = SDL_GPU_SHADERFORMAT_SPIRV;
#endif
    return SDL_CreateGPUShader(game.gpu, &info);
}

static bool make_pipelines(void) {
    SDL_GPUShader *vs = shader(true);
    if (!vs) return false;
    SDL_GPUShader *fs = shader(false);
    if (!fs) { SDL_ReleaseGPUShader(game.gpu, vs); return false; }

    SDL_GPUVertexBufferDescription buffer = {.slot = 0, .pitch = 24};
    SDL_GPUVertexAttribute attrs[] = {
        {.location = 0, .format = SDL_GPU_VERTEXELEMENTFORMAT_FLOAT3, .offset = 0},
        {.location = 1, .format = SDL_GPU_VERTEXELEMENTFORMAT_FLOAT2, .offset = 12},
        {.location = 2, .format = SDL_GPU_VERTEXELEMENTFORMAT_FLOAT, .offset = 20}
    };
    SDL_GPUColorTargetDescription color = {.format = SDL_GetGPUSwapchainTextureFormat(game.gpu, game.window)};
    SDL_GPUGraphicsPipelineCreateInfo info = {
        .vertex_shader = vs, .fragment_shader = fs,
        .vertex_input_state = {.vertex_buffer_descriptions = &buffer, .num_vertex_buffers = 1,
                               .vertex_attributes = attrs, .num_vertex_attributes = 3},
        .primitive_type = SDL_GPU_PRIMITIVETYPE_TRIANGLELIST,
        .rasterizer_state = {.fill_mode = SDL_GPU_FILLMODE_FILL, .cull_mode = SDL_GPU_CULLMODE_NONE,
                             .enable_depth_clip = true},

        .depth_stencil_state = {.compare_op = SDL_GPU_COMPAREOP_LESS_OR_EQUAL,
                                .enable_depth_test = true, .enable_depth_write = true},
        .target_info = {.color_target_descriptions = &color, .num_color_targets = 1,
                        .has_depth_stencil_target = true, .depth_stencil_format = game.depth_format}
    };
    game.world = SDL_CreateGPUGraphicsPipeline(game.gpu, &info);
    color.blend_state.enable_color_write_mask = true;
    color.blend_state.color_write_mask = 0;
    game.cloud_depth = SDL_CreateGPUGraphicsPipeline(game.gpu, &info);
    if (game.world) {
        color.blend_state = (SDL_GPUColorTargetBlendState){
            .src_color_blendfactor = SDL_GPU_BLENDFACTOR_SRC_ALPHA,
            .dst_color_blendfactor = SDL_GPU_BLENDFACTOR_ONE_MINUS_SRC_ALPHA,
            .color_blend_op = SDL_GPU_BLENDOP_ADD,
            .src_alpha_blendfactor = SDL_GPU_BLENDFACTOR_ONE,
            .dst_alpha_blendfactor = SDL_GPU_BLENDFACTOR_ONE_MINUS_SRC_ALPHA,
            .alpha_blend_op = SDL_GPU_BLENDOP_ADD, .enable_blend = true
        };
        info.depth_stencil_state.enable_depth_write = false;
        game.liquid = SDL_CreateGPUGraphicsPipeline(game.gpu, &info);
        info.depth_stencil_state.compare_op = SDL_GPU_COMPAREOP_EQUAL;
        game.hurt = SDL_CreateGPUGraphicsPipeline(game.gpu, &info);
        info.depth_stencil_state.enable_depth_test = false;
        game.hud = SDL_CreateGPUGraphicsPipeline(game.gpu, &info);
    }
    SDL_ReleaseGPUShader(game.gpu, vs);
    SDL_ReleaseGPUShader(game.gpu, fs);
    return game.world && game.hud && game.liquid && game.cloud_depth && game.hurt;
}

static SDL_GPUTexture *texture(Uint32 w, Uint32 h, SDL_GPUTextureFormat format, SDL_GPUTextureUsageFlags usage) {
    SDL_GPUTextureCreateInfo info = {
        .type = SDL_GPU_TEXTURETYPE_2D, .format = format, .usage = usage,
        .width = w, .height = h, .layer_count_or_depth = 1, .num_levels = 1
    };
    return SDL_CreateGPUTexture(game.gpu, &info);
}

static SDL_GPUTransferBuffer *staging(Uint32 size) {
    SDL_GPUTransferBufferCreateInfo info = {.usage = SDL_GPU_TRANSFERBUFFERUSAGE_UPLOAD, .size = size};
    return SDL_CreateGPUTransferBuffer(game.gpu, &info);
}

static bool upload_pixels(SDL_GPUTexture **target, const Uint8 *pixels, Uint32 w, Uint32 h,
                          SDL_GPUTextureFormat format, Uint32 bytes_per_pixel) {
    if (!*target) *target = texture(w, h, format, SDL_GPU_TEXTUREUSAGE_SAMPLER);
    if (!*target) return false;
    Uint32 row = w * bytes_per_pixel, stride = (row + 255u) & ~255u;
    SDL_GPUTransferBuffer *src = staging(stride * h);
    if (!src) return false;
    bool sent = false;
    Uint8 *mapped = SDL_MapGPUTransferBuffer(game.gpu, src, false);
    if (mapped) {
        for (Uint32 y = 0; y < h; ++y) memcpy(mapped + (size_t)y*stride, pixels + (size_t)y*row, row);
        SDL_UnmapGPUTransferBuffer(game.gpu, src);
        SDL_GPUCommandBuffer *cmd = SDL_AcquireGPUCommandBuffer(game.gpu);
        if (cmd) {
            SDL_GPUCopyPass *copy = SDL_BeginGPUCopyPass(cmd);
            SDL_GPUTextureTransferInfo from = {.transfer_buffer = src, .pixels_per_row = stride/bytes_per_pixel, .rows_per_layer = h};
            SDL_GPUTextureRegion to = {.texture = *target, .w = w, .h = h, .d = 1};
            SDL_UploadToGPUTexture(copy, &from, &to, true);
            SDL_EndGPUCopyPass(copy);
            sent = SDL_SubmitGPUCommandBuffer(cmd);
        }
    }
    SDL_ReleaseGPUTransferBuffer(game.gpu, src);
    return sent;
}

LEAN_EXPORT lean_obj_res voxel_gpu_open(b_lean_obj_arg title, b_lean_obj_arg atlas, uint32_t w, uint32_t h) {
    if (game.window) return error("GPU window already open");
    if (!w || !h || w > 16384 || h > 16384 || (uint64_t)w*h*4 != lean_sarray_size(atlas))
        return error("Invalid RGBA atlas dimensions");
    if (!SDL_Init(SDL_INIT_VIDEO)) return sdl_error();
    int width = 1120, height = 700;
    SDL_Rect available;
    if (SDL_GetDisplayUsableBounds(SDL_GetPrimaryDisplay(), &available)) {
        width = SDL_min(width, available.w);
        height = SDL_min(height, SDL_max(1, available.h - 40));
    }
    game.window = SDL_CreateWindow(lean_string_cstr(title), width, height, SDL_WINDOW_RESIZABLE | SDL_WINDOW_HIGH_PIXEL_DENSITY);
    if (!game.window) goto fail;
#if defined(__APPLE__)
    game.gpu = SDL_CreateGPUDevice(SDL_GPU_SHADERFORMAT_MSL, false, "metal");
#else
    game.gpu = SDL_CreateGPUDevice(SDL_GPU_SHADERFORMAT_SPIRV, false, "vulkan");
#endif
    if (!game.gpu || !SDL_ClaimWindowForGPUDevice(game.gpu, game.window)) goto fail;
    game.claimed = true;
    game.depth_format = SDL_GPUTextureSupportsFormat(game.gpu, SDL_GPU_TEXTUREFORMAT_D32_FLOAT,
        SDL_GPU_TEXTURETYPE_2D, SDL_GPU_TEXTUREUSAGE_DEPTH_STENCIL_TARGET)
        ? SDL_GPU_TEXTUREFORMAT_D32_FLOAT : SDL_GPU_TEXTUREFORMAT_D16_UNORM;
    SDL_GPUSamplerCreateInfo sampler = {.min_filter = SDL_GPU_FILTER_NEAREST, .mag_filter = SDL_GPU_FILTER_NEAREST,
        .address_mode_u = SDL_GPU_SAMPLERADDRESSMODE_CLAMP_TO_EDGE, .address_mode_v = SDL_GPU_SAMPLERADDRESSMODE_CLAMP_TO_EDGE,
        .address_mode_w = SDL_GPU_SAMPLERADDRESSMODE_CLAMP_TO_EDGE};
    game.sampler = SDL_CreateGPUSampler(game.gpu, &sampler);
    if (!game.sampler || !make_pipelines() || !upload_pixels(&game.atlas, lean_sarray_cptr(atlas), w, h, SDL_GPU_TEXTUREFORMAT_R8G8B8A8_UNORM, 4)) goto fail;
    if (SDL_InitSubSystem(SDL_INIT_AUDIO))
        game.audio_device = SDL_OpenAudioDevice(SDL_AUDIO_DEVICE_DEFAULT_PLAYBACK, NULL);
    return ok();
fail: {
    lean_obj_res result = sdl_error();
    shutdown_gpu();
    return result;
}
}

static bool vertex_bytes(b_lean_obj_arg data) {
    size_t n = lean_sarray_size(data);
    return n <= UINT32_MAX && n % (24*3) == 0;
}

static bool upload_mesh(SDL_GPUCommandBuffer *cmd, Mesh *m, b_lean_obj_arg data) {
    Uint32 n = (Uint32)lean_sarray_size(data);
    if (!n) { m->count = 0; return true; }
    if (m->capacity < n) {
        Mesh replacement = {.capacity = n};
        SDL_GPUBufferCreateInfo info = {.usage = SDL_GPU_BUFFERUSAGE_VERTEX, .size = n};
        replacement.vertices = SDL_CreateGPUBuffer(game.gpu, &info);
        replacement.upload = staging(n);
        if (!replacement.vertices || !replacement.upload) { free_mesh(&replacement); return false; }
        free_mesh(m);
        *m = replacement;
    }
    void *p = SDL_MapGPUTransferBuffer(game.gpu, m->upload, true);
    if (!p) return false;
    memcpy(p, lean_sarray_cptr(data), n);
    SDL_UnmapGPUTransferBuffer(game.gpu, m->upload);
    SDL_GPUCopyPass *copy = SDL_BeginGPUCopyPass(cmd);
    SDL_GPUTransferBufferLocation from = {.transfer_buffer = m->upload};
    SDL_GPUBufferRegion to = {.buffer = m->vertices, .size = n};
    SDL_UploadToGPUBuffer(copy, &from, &to, true);
    SDL_EndGPUCopyPass(copy);
    m->count = n / 24;
    return true;
}

LEAN_EXPORT lean_obj_res voxel_gpu_light(b_lean_obj_arg field) {
    if (!game.gpu || lean_sarray_size(field) != 80*40*80) return error("Invalid light volume");

    if (!upload_pixels(&game.lightmap, lean_sarray_cptr(field), 256, 1000, SDL_GPU_TEXTUREFORMAT_R8_UNORM, 1))
        return sdl_error();
    return ok();
}

LEAN_EXPORT lean_obj_res voxel_gpu_mesh(b_lean_obj_arg vertices, uint8_t kind) {
    if (!game.gpu || kind > 3 || !vertex_bytes(vertices)) return error("Invalid triangle mesh or closed window");
    SDL_GPUCommandBuffer *cmd = SDL_AcquireGPUCommandBuffer(game.gpu);
    if (!cmd) return sdl_error();
    if (!upload_mesh(cmd, kind == 3 ? &game.wield : kind == 2 ? &game.clouds : kind == 1 ? &game.water : &game.mesh, vertices)) {
        SDL_CancelGPUCommandBuffer(cmd);
        return sdl_error();
    }
    return SDL_SubmitGPUCommandBuffer(cmd) ? ok() : sdl_error();
}

static void draw(SDL_GPUCommandBuffer *cmd, SDL_GPURenderPass *pass, const Mesh *m,
                 SDL_GPUGraphicsPipeline *pipeline, const void *matrix, float light[16],
                 float mode, Uint32 start, Uint32 count) {
    if (!count) return;
    SDL_GPUBufferBinding vb = {.buffer = m->vertices};
    SDL_GPUTextureSamplerBinding samplers[] = {
        {.texture = game.atlas, .sampler = game.sampler},
        {.texture = game.lightmap ? game.lightmap : game.atlas, .sampler = game.sampler}
    };
    SDL_BindGPUGraphicsPipeline(pass, pipeline);
    SDL_BindGPUVertexBuffers(pass, 0, &vb, 1);
    SDL_BindGPUFragmentSamplers(pass, 0, samplers, 2);
    SDL_PushGPUVertexUniformData(cmd, 0, matrix, sizeof(identity));
    light[3] = mode;
    SDL_PushGPUFragmentUniformData(cmd, 0, light, 16*sizeof(float));
    SDL_DrawGPUPrimitives(pass, count, 1, start, 0);
}

static uint32_t read_u32le(const uint8_t *p) {
    return p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}

LEAN_EXPORT lean_obj_res voxel_gpu_frame(b_lean_obj_arg mvp, b_lean_obj_arg overlay,
                                         b_lean_obj_arg sky, b_lean_obj_arg lighting, b_lean_obj_arg actors, b_lean_obj_arg clouds,
                                         b_lean_obj_arg wield, b_lean_obj_arg hurt_ranges, uint32_t character_vertices, uint32_t panel_vertices, uint32_t portal_vertices) {
    if (portal_vertices % 3 || portal_vertices > lean_sarray_size(actors)/24 || character_vertices > lean_sarray_size(actors)/24-portal_vertices)
        return error("Invalid portal mesh");
    if (panel_vertices % 3 || panel_vertices > lean_sarray_size(overlay)/24)
        return error("Invalid inventory panel vertex count");
    if (character_vertices % 3 || character_vertices > lean_sarray_size(actors)/24)
        return error("Invalid character vertex count");
    size_t range_bytes = lean_sarray_size(hurt_ranges);
    const uint8_t *ranges = lean_sarray_cptr(hurt_ranges);
    if (range_bytes % 8) return error("Truncated damage draw range");
    uint32_t end = 0;
    for (size_t i = 0; i < range_bytes; i += 8) {
        uint32_t first = read_u32le(ranges + i), count = read_u32le(ranges + i + 4);
        if (first < end || first % 3 || count % 3 || first > character_vertices || count > character_vertices-first)
            return error("Invalid damage draw range");
        end = first + count;
    }
    size_t wield_bytes = lean_sarray_size(wield);
    if ((panel_vertices && wield_bytes != sizeof(identity)) ||
        (!panel_vertices && wield_bytes && wield_bytes != 22*sizeof(float)))
        return error("Invalid foreground transform or lighting");
    size_t cloud_bytes = lean_sarray_size(clouds);
    if (cloud_bytes && cloud_bytes != 19*sizeof(float)) return error("Invalid cloud transform or tint");
    if (lean_sarray_size(lighting) != 16*sizeof(float) || !vertex_bytes(actors) || !vertex_bytes(sky) || (lean_sarray_size(sky) && lean_sarray_size(sky) < 6*24))
        return error("Invalid sky geometry or lighting parameters");
    float light[16];
    memcpy(light, lean_sarray_cptr(lighting), sizeof(light));
    if (!game.gpu || lean_sarray_size(mvp) != 64 || !vertex_bytes(overlay)) return error("Invalid GPU frame");
    SDL_GPUCommandBuffer *cmd = SDL_AcquireGPUCommandBuffer(game.gpu);
    if (!cmd) return sdl_error();
    SDL_GPUTexture *back = NULL;
    Uint32 w, h;
    if (!SDL_WaitAndAcquireGPUSwapchainTexture(cmd, game.window, &back, &w, &h)) {
        SDL_CancelGPUCommandBuffer(cmd);
        return sdl_error();
    }
    if (back) {
        if (!game.depth || game.width != w || game.height != h) {
            SDL_GPUTexture *depth = texture(w, h, game.depth_format, SDL_GPU_TEXTUREUSAGE_DEPTH_STENCIL_TARGET);
            if (!depth) goto failed_frame;
            if (game.depth) SDL_ReleaseGPUTexture(game.gpu, game.depth);
            game.depth = depth; game.width = w; game.height = h;
        }
        if (!upload_mesh(cmd, &game.overlay, overlay) || !upload_mesh(cmd, &game.sky, sky)
            || !upload_mesh(cmd, &game.actors, actors)) goto failed_frame;
        SDL_GPUColorTargetInfo color = {.texture = back, .clear_color = {light[4],light[5],light[6],1},
            .load_op = SDL_GPU_LOADOP_CLEAR, .store_op = SDL_GPU_STOREOP_STORE};
        SDL_GPUDepthStencilTargetInfo depth = {.texture = game.depth, .clear_depth = 1.0f,
            .load_op = SDL_GPU_LOADOP_CLEAR, .store_op = SDL_GPU_STOREOP_DONT_CARE, .cycle = true};
        SDL_GPURenderPass *pass = SDL_BeginGPURenderPass(cmd, &color, 1, &depth);
        if (!game.sky.count) {

            draw(cmd, pass, &game.overlay, game.hud, identity, light, 1, 0, game.overlay.count);
            SDL_EndGPURenderPass(pass);
            return SDL_SubmitGPUCommandBuffer(cmd) ? ok() : sdl_error();
        }
        draw(cmd, pass, &game.sky, game.hud, identity, light, 2, 0, 6);
        draw(cmd, pass, &game.sky, game.hud, identity, light, 1, 6, game.sky.count-6);
        if (cloud_bytes && game.clouds.count) {
            float cloud_light[16];
            const uint8_t *cloud_frame = lean_sarray_cptr(clouds);
            memcpy(cloud_light, light, sizeof(cloud_light));
            memcpy(cloud_light, cloud_frame + 16*sizeof(float), 3*sizeof(float));
            cloud_light[14] = 192.0f;
            cloud_light[15] = 160.0f;

            draw(cmd, pass, &game.clouds, game.cloud_depth, cloud_frame, cloud_light, 4, 0, game.clouds.count);
            draw(cmd, pass, &game.clouds, game.liquid, cloud_frame, cloud_light, 4, 0, game.clouds.count);
        }
        draw(cmd, pass, &game.mesh, game.world, lean_sarray_cptr(mvp), light, 0, 0, game.mesh.count);
        uint32_t first = 0;
        for (size_t i = 0; i < range_bytes; i += 8) {
            uint32_t start = read_u32le(ranges + i), count = read_u32le(ranges + i + 4);
            draw(cmd, pass, &game.actors, game.world, lean_sarray_cptr(mvp), light, 4, first, start+count-first);
            draw(cmd, pass, &game.actors, game.hurt, lean_sarray_cptr(mvp), light, 6, start, count);
            first = start+count;
        }
        draw(cmd, pass, &game.actors, game.world, lean_sarray_cptr(mvp), light, 4, first, character_vertices-first);
        draw(cmd, pass, &game.actors, game.world, lean_sarray_cptr(mvp), light, 0, character_vertices, game.actors.count-character_vertices-portal_vertices);
        draw(cmd, pass, &game.water, game.liquid, lean_sarray_cptr(mvp), light, 3, 0, game.water.count);
        if (portal_vertices)
            draw(cmd, pass, &game.actors, game.liquid, lean_sarray_cptr(mvp), light, 4, game.actors.count-portal_vertices, portal_vertices);
        draw(cmd, pass, &game.overlay, game.hud, identity, light, 1, 0, panel_vertices);
        if (wield_bytes && game.wield.count) {

            SDL_EndGPURenderPass(pass);
            color.load_op = SDL_GPU_LOADOP_LOAD;
            pass = SDL_BeginGPURenderPass(cmd, &color, 1, &depth);
            const uint8_t *frame = lean_sarray_cptr(wield);
            if (!panel_vertices) memcpy(light+4, frame + sizeof(identity), 6*sizeof(float));
            draw(cmd, pass, &game.wield, game.world, frame, light, panel_vertices ? 1 : 5, 0, game.wield.count);
        }
        draw(cmd, pass, &game.overlay, game.hud, identity, light, 1, panel_vertices, game.overlay.count-panel_vertices);
        SDL_EndGPURenderPass(pass);
    }
    return SDL_SubmitGPUCommandBuffer(cmd) ? ok() : sdl_error();
failed_frame: {

    lean_obj_res result = sdl_error();
    SDL_SubmitGPUCommandBuffer(cmd);
    return result;
}
}

#define BIT(n) (UINT64_C(1) << (n))

LEAN_EXPORT lean_obj_res voxel_audio_pickup(b_lean_obj_arg pcm, float pitch, float gain) {
    const size_t n = lean_sarray_size(pcm);
    if (!n || n > INT32_MAX || n % 2) return error("Invalid pickup PCM");
    if (!game.audio_device) return ok();
    const SDL_AudioSpec spec = {.format = SDL_AUDIO_S16LE, .channels = 1, .freq = 44100};
    const unsigned count = SDL_arraysize(game.voices);
    unsigned slot = game.next_voice;
    for (unsigned i = 0; i < count; ++i) {
        unsigned candidate = (game.next_voice+i)%count;
        SDL_AudioStream *s = game.voices[candidate];
        if (s && SDL_GetAudioStreamQueued(s) == 0 && SDL_GetAudioStreamAvailable(s) == 0) {
            slot = candidate;
            break;
        }
        if (!s && game.voices[slot]) slot = candidate;
    }
    SDL_AudioStream *voice = game.voices[slot];
    if (!voice) {
        voice = SDL_CreateAudioStream(&spec, &spec);
        if (!voice) return ok();
        if (!SDL_BindAudioStream(game.audio_device, voice)) {
            SDL_DestroyAudioStream(voice);
            return ok();
        }
        game.voices[slot] = voice;
    }
    game.next_voice = (slot+1)%count;
    SDL_ClearAudioStream(voice);
    SDL_SetAudioStreamFrequencyRatio(voice, pitch);
    SDL_SetAudioStreamGain(voice, gain);
    SDL_PutAudioStreamData(voice, lean_sarray_cptr(pcm), (int)n);
    SDL_FlushAudioStream(voice);
    return ok();
}

static uint64_t pointer_position(float x, float y) {
    int w = 1, h = 1;
    SDL_GetWindowSize(game.window, &w, &h);
    uint64_t u = (uint16_t)SDL_clamp(65535.0f*x / SDL_max(1,w), 0.0f, 65535.0f);
    uint64_t v = (uint16_t)SDL_clamp(65535.0f*y / SDL_max(1,h), 0.0f, 65535.0f);
    return u | (v << 16);
}

static bool queue_menu_event(uint64_t event) {
    if (game.event_count == game.event_capacity) {
        size_t cap = game.event_capacity ? game.event_capacity*2 : 16;
        if (cap <= game.event_capacity || cap > SIZE_MAX / sizeof(uint64_t)) return false;
        uint64_t *storage = SDL_realloc(game.menu_events, cap*sizeof(*storage));
        if (!storage) return false;
        game.menu_events = storage;
        game.event_capacity = cap;
    }
    game.menu_events[game.event_count++] = event;
    return true;
}

static bool queue_pointer(unsigned kind, float x, float y) {
    return queue_menu_event(pointer_position(x,y) | ((uint64_t)kind << 32)
        | (game.modifiers & SDL_KMOD_SHIFT ? BIT(40) : 0));
}

LEAN_EXPORT lean_obj_res voxel_gpu_text_input(uint8_t enabled) {
    bool changed = enabled ? SDL_StartTextInput(game.window) : SDL_StopTextInput(game.window);
    return changed ? ok() : sdl_error();
}

LEAN_EXPORT lean_obj_res voxel_gpu_menu_event(void) {
    uint64_t event = game.event_index < game.event_count ? game.menu_events[game.event_index++] : 0;
    return lean_io_result_mk_ok(lean_box_uint64(event));
}

LEAN_EXPORT lean_obj_res voxel_gpu_menu(uint8_t open) {
    if (!game.window) return error("GPU window is closed");
    if (open && !game.menu) {
        game.restore_capture = SDL_GetWindowRelativeMouseMode(game.window);
        SDL_SetWindowRelativeMouseMode(game.window, false);
        SDL_GetMouseState(&game.menu_x, &game.menu_y);
    } else if (!open && game.menu && game.restore_capture && SDL_GetKeyboardFocus() == game.window) {
        SDL_SetWindowRelativeMouseMode(game.window, true);
        game.ignore_capture_click = (SDL_GetMouseState(NULL, NULL) & SDL_BUTTON_LMASK) != 0;
    }
    game.menu = open;
    game.event_count = game.event_index = 0;
    return ok();
}

LEAN_EXPORT lean_obj_res voxel_gpu_pointer(void) {
    if (!game.window) return error("GPU window is closed");
    float x,y;
    SDL_GetMouseState(&x,&y);
    uint64_t flags = pointer_position(x,y) | ((uint64_t)game.hotbar << 32);
    if (SDL_GetWindowRelativeMouseMode(game.window)) flags |= BIT(36);
    if (game.punch_pressed) flags |= BIT(37);
    if (game.toss) flags |= BIT(38);
    if (game.toss_all) flags |= BIT(39);
    if (game.interact_shift) flags |= BIT(40);
    if (game.change_camera) flags |= BIT(41);
    if (game.notebook) flags |= BIT(43);
    if (!game.menu && SDL_GetKeyboardFocus() == game.window) {
        const bool *keys = SDL_GetKeyboardState(NULL);
        if (keys[SDL_SCANCODE_LSHIFT] || keys[SDL_SCANCODE_RSHIFT]) flags |= BIT(42);
    }
    flags |= (uint64_t)(uint8_t)(int8_t)SDL_clamp(game.scroll,-127,127) << 48;
    return lean_io_result_mk_ok(lean_box_uint64(flags));
}

LEAN_EXPORT lean_obj_res voxel_gpu_poll(void) {
    if (!game.window) return error("GPU window is closed");
    uint64_t flags = 0;
    double dx = 0, dy = 0;
    game.hotbar = 0;
    game.scroll = 0;
    game.punch_pressed = game.toss = game.toss_all = game.interact_shift = game.change_camera = game.notebook = false;
    if (game.event_index == game.event_count) game.event_count = game.event_index = 0;
    SDL_Event event;
    while (SDL_PollEvent(&event)) {
        switch (event.type) {
        case SDL_EVENT_QUIT:
        case SDL_EVENT_WINDOW_CLOSE_REQUESTED:
            flags |= BIT(0);
            break;
        case SDL_EVENT_WINDOW_FOCUS_LOST:
            game.modifiers = SDL_KMOD_NONE;
            SDL_SetWindowRelativeMouseMode(game.window, false);
            dx = dy = 0;
            game.restore_capture = false;
            game.ignore_capture_click = true;
            flags |= BIT(22);
            break;
        case SDL_EVENT_TEXT_INPUT:
            for (const char *p = event.text.text; *p;) {
                uint32_t ch = SDL_StepUTF8(&p, NULL);
                if (ch >= 32 && ch != 127 && !queue_menu_event(((uint64_t)9 << 32) | ch))
                    return error("Cannot queue text input");
            }
            break;
        case SDL_EVENT_MOUSE_MOTION:
            game.menu_x = event.motion.x; game.menu_y = event.motion.y;
            if (SDL_GetWindowRelativeMouseMode(game.window)) {
                dx += event.motion.xrel; dy += event.motion.yrel;
            }
            break;
        case SDL_EVENT_MOUSE_BUTTON_DOWN:
            game.menu_x = event.button.x; game.menu_y = event.button.y;
            if (game.menu) {
                unsigned kind = event.button.button == SDL_BUTTON_LEFT ? 1 : event.button.button == SDL_BUTTON_RIGHT ? 2 : 0;
                if (kind && !queue_pointer(kind,event.button.x,event.button.y)) return error("Cannot queue pointer event");
            } else if (SDL_GetWindowRelativeMouseMode(game.window)) {
                if (event.button.button == SDL_BUTTON_LEFT) game.punch_pressed = true;
                if (event.button.button == SDL_BUTTON_RIGHT) {
                    flags |= BIT(6);
                    game.interact_shift = (game.modifiers & SDL_KMOD_SHIFT) != 0;
                }
            } else if (event.button.button == SDL_BUTTON_LEFT) {
                SDL_SetWindowRelativeMouseMode(game.window, true);
                game.ignore_capture_click = true;
            }
            break;
        case SDL_EVENT_MOUSE_WHEEL:
            game.scroll += (int)(event.wheel.direction == SDL_MOUSEWHEEL_FLIPPED ? -event.wheel.y : event.wheel.y);
            break;
        case SDL_EVENT_MOUSE_BUTTON_UP:
            game.menu_x = event.button.x; game.menu_y = event.button.y;
            if (game.menu) {
                unsigned kind = event.button.button == SDL_BUTTON_LEFT ? 3 : event.button.button == SDL_BUTTON_RIGHT ? 4 : 0;
                if (kind && !queue_pointer(kind,event.button.x,event.button.y)) return error("Cannot queue pointer event");
            }
            if (event.button.button == SDL_BUTTON_LEFT) {
                flags |= BIT(22);
                game.ignore_capture_click = false;
            }
            break;
        case SDL_EVENT_KEY_UP:
            game.modifiers = event.key.mod;
            if (event.key.scancode == SDL_SCANCODE_X) flags |= BIT(22);
            break;
        case SDL_EVENT_KEY_DOWN:
            game.modifiers = event.key.mod;
            if (event.key.scancode == SDL_SCANCODE_BACKSPACE && SDL_TextInputActive(game.window)) {
                if (!queue_pointer(8, 0, 0)) return error("Cannot queue backspace");
                break;
            }
            if (event.key.scancode == SDL_SCANCODE_TAB && SDL_TextInputActive(game.window)) {
                if (!event.key.repeat && !queue_menu_event((uint64_t)10 << 32)) return error("Cannot queue tab");
                break;
            }
            if (event.key.repeat) break;
            switch (event.key.scancode) {
            case SDL_SCANCODE_ESCAPE:
                flags |= BIT(23) | BIT(22);
                break;
            case SDL_SCANCODE_V: game.notebook = true; break;
            case SDL_SCANCODE_F5: game.change_camera = true; break;
            case SDL_SCANCODE_Q:
                game.toss = true; game.toss_all = (event.key.mod & SDL_KMOD_CTRL) != 0; break;
            case SDL_SCANCODE_X: game.punch_pressed = true; break;
            case SDL_SCANCODE_LEFT: flags |= BIT(24); break;
            case SDL_SCANCODE_RIGHT: flags |= BIT(25); break;
            case SDL_SCANCODE_UP: flags |= BIT(26); break;
            case SDL_SCANCODE_DOWN: flags |= BIT(27); break;
            case SDL_SCANCODE_BACKSPACE: flags |= BIT(28); break;
            case SDL_SCANCODE_RETURN:
            case SDL_SCANCODE_KP_ENTER: flags |= BIT(29); break;
            case SDL_SCANCODE_F: flags |= BIT(12); break;
            case SDL_SCANCODE_G: flags |= BIT(30); break;
            case SDL_SCANCODE_R: flags |= BIT(31); break;
            case SDL_SCANCODE_E:
                flags |= BIT(6); game.interact_shift = (event.key.mod & SDL_KMOD_SHIFT) != 0; break;
            case SDL_SCANCODE_C: flags |= event.key.mod & SDL_KMOD_SHIFT ? BIT(8) : BIT(7); break;
            case SDL_SCANCODE_SPACE: flags |= BIT(13); break;
            case SDL_SCANCODE_M: flags |= BIT(18); break;
            case SDL_SCANCODE_TAB: flags |= BIT(19); break;
            case SDL_SCANCODE_I: flags |= BIT(20); break;
            default:
                if (event.key.scancode >= SDL_SCANCODE_1 && event.key.scancode <= SDL_SCANCODE_9) {
                    unsigned slot = (unsigned)(event.key.scancode - SDL_SCANCODE_1);
                    if (!game.menu) game.hotbar = slot+1;
                    else if (!queue_pointer(16+slot,game.menu_x,game.menu_y)) return error("Cannot queue hotbar swap");
                }
            }
            break;
        }
    }
    if (SDL_GetKeyboardFocus() == game.window) {
        const bool *keys = SDL_GetKeyboardState(NULL);
        if (keys[SDL_SCANCODE_SPACE]) flags |= BIT(5);
        if (keys[SDL_SCANCODE_X] || (SDL_GetWindowRelativeMouseMode(game.window) &&
            !game.ignore_capture_click && (SDL_GetMouseState(NULL, NULL) & SDL_BUTTON_LMASK)))
            flags |= BIT(21);
        const SDL_Scancode move[] = {SDL_SCANCODE_W, SDL_SCANCODE_S, SDL_SCANCODE_A, SDL_SCANCODE_D};
        const SDL_Scancode look[] = {SDL_SCANCODE_LEFT, SDL_SCANCODE_RIGHT, SDL_SCANCODE_UP, SDL_SCANCODE_DOWN};
        for (unsigned i = 0; i < 4; ++i) {
            if (keys[move[i]]) flags |= BIT(1+i);
            if (keys[look[i]]) flags |= BIT(14+i);
        }
    }
    flags |= (uint64_t)(uint16_t)(int16_t)SDL_clamp(dx, -32768, 32767) << 32;
    flags |= (uint64_t)(uint16_t)(int16_t)SDL_clamp(dy, -32768, 32767) << 48;
    return lean_io_result_mk_ok(lean_box_uint64(flags));
}

LEAN_EXPORT lean_obj_res voxel_gpu_size(void) {
    int w, h;
    if (!game.window || !SDL_GetWindowSizeInPixels(game.window, &w, &h)) return sdl_error();
    return lean_io_result_mk_ok(lean_box_uint64((uint32_t)w | ((uint64_t)(uint32_t)h << 32)));
}

LEAN_EXPORT lean_obj_res voxel_gpu_title(b_lean_obj_arg title) {
    if (!game.window || !SDL_SetWindowTitle(game.window, lean_string_cstr(title))) return sdl_error();
    return ok();
}

LEAN_EXPORT lean_obj_res voxel_gpu_close(void) {
    shutdown_gpu();
    return ok();
}
