#version 450
layout(location=0) in vec2 texcoord;
layout(location=1) in float brightness;
layout(location=2) in float depth;
layout(location=3) in vec3 mapPosition;
layout(set=2,binding=0) uniform sampler2D atlas;
layout(set=2,binding=1) uniform sampler2D lightMap;
layout(set=3,binding=0) uniform Lighting { vec4 ambient; vec4 horizon; vec4 zenith; vec4 water; } light;
layout(location=0) out vec4 color;

vec3 liquidPattern(vec2 flow, int side, vec3 pos, float time) {
    int plane = side % 4;
    bool wall = plane == 1 || plane == 2;
    float strength = length(flow);
    bool moving = strength > 0.035 || side >= 4;
    vec2 stream;
    if (wall) {
        float across = plane == 1 ? pos.z : pos.x;
        stream = vec2(across*1.5,-pos.y*0.875);
        if (moving) stream.y -= time*(side >= 4 ? 1.50 : 0.75);
    } else if (strength > 0.035) {
        vec2 dir = flow/strength;
        stream = vec2(dot(pos.xz,vec2(-dir.y,dir.x))*1.5,dot(pos.xz,dir)*0.75-time*0.625);
    } else {
        stream = pos.xz + 0.045*vec2(sin(6.283185*(pos.z/4.0+time/8.0)),cos(6.283185*(pos.x/4.0-time/8.0)));
    }
    vec2 pixel = floor(fract(stream)*16.0);
    vec2 grid = pixel/16.0;
    float ridge = cos(6.283185*(grid.x + 0.16*sin(6.283185*grid.y)));
    float glint = smoothstep(0.58,0.96,ridge)*smoothstep(-0.28,0.70,cos(6.283185*(grid.y-grid.x*0.5)));
    float row = wall ? 16.0 : 0.0;
    return vec3((144.5+pixel.x)/256.0,(row+0.5+pixel.y)/256.0,glint*(moving ? 1.0 : 0.2));
}

vec2 lightCell(ivec3 p) {
    p += ivec3(32,16,32);
    if (any(lessThan(p,ivec3(0))) || any(greaterThanEqual(p,ivec3(80,40,80)))) return vec2(15,0);
    int i = (p.z*40+p.y)*80+p.x;
    int v = int(round(texelFetch(lightMap,ivec2(i%256,i/256),0).r*255.0));
    return vec2(float(v/16),float(v%16));
}
vec3 localLight(vec3 pos) {

    vec2 level = max(lightCell(ivec3(floor(pos+0.001))),lightCell(ivec3(floor(pos-0.001))));
    float x = max(level.x-light.horizon.w,level.y)/15.0;
    return light.ambient.rgb * (0.05+0.95*x/(4.0-3.0*x));
}
void main() {
    if (light.ambient.w == 2.0) {
        float altitude = light.zenith.w + (0.5 - texcoord.y) * 1.3;
        color = vec4(mix(light.horizon.rgb, light.zenith.rgb, smoothstep(-0.12, 0.92, altitude)), 1.0);
        return;
    }
    if (light.ambient.w == 6.0) {

        float fog = clamp((depth-light.water.z)/light.water.w,0.0,1.0);
        vec3 red = vec3(clamp(brightness*light.ambient.r,0.0,1.0),0.0,0.0);
        color = vec4(mix(red,light.horizon.rgb,fog),0.4);
        return;
    }
    vec2 atlasScale = vec2(1.0,256.0/float(textureSize(atlas,0).y));
    vec4 texel;
    float shade = brightness;
    if (light.ambient.w == 3.0) {
        int side = int(brightness+0.5);
        vec3 pattern = liquidPattern(texcoord,side,mapPosition,light.water.x);
        texel = texture(atlas,pattern.xy*atlasScale);
        texel.rgb += vec3(0.11,0.19,0.24)*pattern.z;
        if (side % 4 == 0 && light.water.y > mapPosition.y) {
            float g = 1.0-clamp((light.water.y-mapPosition.y)/max(depth,0.01),0.0,1.0);
            texel.rgb = mix(texel.rgb,light.horizon.rgb,0.42*g*g);
            texel.a += 0.20*g*g;
        }
        shade = 1.0;
    } else {
        texel = texture(atlas, texcoord*atlasScale);
        if (texel.a < 0.01) discard;
        vec2 pixel = floor(texcoord * 256.0);
        if (light.ambient.w == 0.0 && pixel.x >= 240.0 && pixel.y >= 192.0 && pixel.y < 208.0) {
            vec2 p = mod(pixel,16.0) * 0.3926991;
            float t = floor(light.water.x*10.0)*0.1;
            float heat = 0.5 + 0.25*sin(p.x+sin(p.y+t)+t) + 0.25*cos(p.y*2.0+cos(p.x-t));
            vec3 lava = vec3(1.0,0.18+0.79*heat*heat,0.025+0.37*pow(heat,5.0));
            float fog = clamp((depth-light.water.z)/light.water.w,0.0,1.0);
            color = vec4(mix(lava,light.horizon.rgb,fog),1.0);
            return;
        }
        if (light.ambient.w == 5.0) {
            int side = int(brightness+0.5);
            color = vec4(texel.rgb*(side < 4 ? light.horizon[side] : light.zenith[side-4]),texel.a);
            return;
        }
        if (light.ambient.w == 1.0) {
            color = vec4(texel.rgb*brightness,texel.a);
            return;
        }
    }
    float fog = clamp((depth-light.water.z)/light.water.w,0.0,1.0);
    color = vec4(mix(texel.rgb*shade*(light.ambient.w == 4.0 ? light.ambient.rgb : localLight(mapPosition)),light.horizon.rgb,fog),texel.a);
}
