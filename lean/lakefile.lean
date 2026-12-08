import Lake
open Lake DSL

package «NonAbelianSeidel» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «NonAbelianSeidel» where
  roots := #[`NonAbelianSeidel]
