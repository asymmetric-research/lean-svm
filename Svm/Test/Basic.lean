/-!
# Test support

`lake test` builds the `SvmTest` library and runs `TestMain`, which runs
the tests in `Svm/Test`. Their inputs live in `Svm/Test/data`.
-/

namespace Svm.Test

/-- A file in `Svm/Test/data`. The driver is built at
`<package>/.lake/build/bin`, so the path does not depend on the working
directory `lake` was started from. -/
def dataFile (rel : System.FilePath) : IO System.FilePath := do
  let exe ← IO.appPath
  let some root := exe.parent >>= (·.parent) >>= (·.parent) >>= (·.parent)
    | throw (IO.userError s!"cannot locate the package root from {exe}")
  return root / "Svm" / "Test" / "data" / rel

end Svm.Test
