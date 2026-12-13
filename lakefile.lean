import Lake
open Lake DSL System

package «lean-voxel» where
  version := v!"0.24.2"

@[default_target]
lean_lib Voxel

private def sdlDir (kind : String) : IO String := do
  let result ← IO.Process.output { cmd := "pkg-config", args := #[s!"--variable={kind}", "sdl3"] }
  if result.exitCode != 0 then throw (IO.userError "Install SDL3 development headers and pkg-config")
  return result.stdout.trimAscii.toString

private def nativeLink : IO (Array String) := do
  let name := if System.Platform.isOSX then "libSDL3.dylib" else "libSDL3.so"
  return #[(System.FilePath.mk (← sdlDir "libdir") / name).toString, "-lz"]

@[default_target]
lean_exe proofcubed where
  root := `ProofCubed
  moreLinkArgs := run_io nativeLink

extern_lib voxel_gpu pkg := do
  let native := pkg.dir / "native"
  let inc := (← getLeanIncludeDir).toString
  let weak := #["-I", inc, "-I", ← sdlDir "includedir", "-I", native.toString]
  let objects ← #["gpu", "inflate", "clock_source", "clock_shim"].mapM fun name => do
    let src ← inputTextFile (native / (name ++ ".c"))
    buildO (pkg.buildDir / "native" / (name ++ ".o")) src weak #["-std=c11", "-O2", "-fPIC"] "cc" do
      let headers : Array FilePath := if name == "gpu" then #["shaders/vert.inc", "shaders/frag.inc"] else #["clock.h"]
      mixTraceArray <$> headers.mapM fun h => computeTrace (TextFilePath.mk (native / h))
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "voxel_gpu") objects
