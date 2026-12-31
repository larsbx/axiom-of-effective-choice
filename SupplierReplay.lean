import SupplierControls

open AEC.Supplier AEC.Supplier.Controls

def main : IO Unit := do
  for (title, r, sender, h, i, m, expected) in [
      ("first orbit", live, 7, message, false, (false,true), "selected true"),
      ("second orbit", live, 7, message, false, (true,true), "selected false"),
      ("fixed second row", live, 7, message, true, (false,false), "blocked true true"),
      ("revoked", withdrawn, 7, message, false, (false,true), "denied"),
      ("wrong sender", live, 8, message, false, (false,true), "denied"),
      ("old epoch", {live with epoch := 4}, 7, message, false, (false,true), "denied")] do
    let got := match run r sender h i m with
      | .denied => "denied"
      | .blocked a => s!"blocked {a.1} {a.2}"
      | .selected x => s!"selected {readEvidence x}"
    unless got == expected do throw (IO.userError s!"{title} expected {expected}, got {got}")
    IO.println s!"{title} -> {got}"
  unless plan live 7 message catalog 1 == none &&
      plan live 7 message catalog 2 == some false &&
      plan withdrawn 7 message catalog 10 == none do
    throw (IO.userError "unexpected planning result")
  IO.println "supplier planning passed"
