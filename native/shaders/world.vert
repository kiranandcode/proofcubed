#version 450
layout(location=0) in vec3 position;
layout(location=1) in vec2 uv;
layout(location=2) in float shade;
layout(set=1,binding=0) uniform Camera { mat4 mvp; } camera;
layout(location=0) out vec2 texcoord;
layout(location=1) out float brightness;
layout(location=2) out float depth;
layout(location=3) out vec3 mapPosition;
void main() {
    gl_Position = camera.mvp * vec4(position, 1.0);
    texcoord = uv;
    brightness = shade;
    depth = gl_Position.w;
    mapPosition = position;
}
