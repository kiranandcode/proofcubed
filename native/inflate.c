#include <lean/lean.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <zlib.h>

LEAN_EXPORT lean_obj_res voxel_inflate(b_lean_obj_arg bytes) {
    const unsigned limit = 16u * 1024u * 1024u;
    size_t n = lean_sarray_size(bytes);
    if (n > limit) return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("Compressed NBT too large")));
    z_stream stream = {0};
    stream.next_in = (Bytef *)lean_sarray_cptr(bytes);
    stream.avail_in = (uInt)n;
    if (inflateInit2(&stream, 15 + 32) != Z_OK)
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("zlib initialisation failed")));
    unsigned cap = 65536;
    Bytef *data = malloc(cap);
    int rc = Z_MEM_ERROR;
    while (data) {
        stream.next_out = data + stream.total_out;
        stream.avail_out = cap - stream.total_out;
        rc = inflate(&stream, Z_NO_FLUSH);
        if (rc != Z_OK || stream.avail_out != 0 || cap == limit) break;
        cap *= 2;
        Bytef *next = realloc(data, cap);
        if (!next) { rc = Z_MEM_ERROR; break; }
        data = next;
    }
    size_t count = stream.total_out;
    int valid = rc == Z_STREAM_END && stream.avail_in == 0;
    inflateEnd(&stream);
    if (!valid) {
        free(data);
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("Invalid or oversized compressed NBT")));
    }
    lean_object *result = lean_alloc_sarray(1, count, count);
    memcpy(lean_sarray_cptr(result), data, count);
    free(data);
    return lean_io_result_mk_ok(result);
}
