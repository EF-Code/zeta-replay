import ZrTransportAuto
class Ready (b : Bool) : Prop where
  witness : b = true
instance : Ready true := ⟨rfl⟩

def hiddenIndex := true
theorem discloseIndex : hiddenIndex = true := rfl
attribute [irreducible] hiddenIndex
