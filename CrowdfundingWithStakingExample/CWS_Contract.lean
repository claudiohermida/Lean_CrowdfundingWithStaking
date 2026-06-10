import Mathlib

abbrev Addr := String
abbrev Amount := Int

/-- Data for a contributor who is also a potential staker -/
structure Contributor where
  addr : Addr                 -- address to identify the contributor
  principal : Amount          -- amount contributed
  withdrawnInterest : Amount  -- amount withdrawn as interest
  startYear : Nat             -- year of contribution
  deriving Repr



structure Campaign where
  goal : Amount               -- amount to be raised for the campaign
  raised : Amount             -- amount raised so far
  isClosed : Bool             -- whether the campaign is accepting contributions
  deriving Repr

/-- NOTE: 'ledger' should use an AssociationList addr |-> Contributor.Data,
a list of pairs with the property that the list of keys has no duplicates
-/

structure State where
  ledger : List Contributor   -- list of contributors
  campaign : Campaign         -- campaign details
  currentYear : Nat           -- current year in the simulation (clock)
  deriving Repr

namespace CrowdfundingWithStaking

/-- 5% APR compounded yearly -/
def calculateTotalValue (principal : Amount) (years : Nat) : Amount :=
  match years with
  | 0 => principal
  | n + 1 => (calculateTotalValue principal n * 105) / 100

/-- Calculate interest: only if campaign is closed and goal was met -/
def getAccruedInterest (c : Contributor) (camp : Campaign) (currentYear : Nat) : Amount :=
  if !camp.isClosed || camp.raised < camp.goal || currentYear < c.startYear then 0
  else
    let years := currentYear - c.startYear
    let totalPotential := calculateTotalValue c.principal years
    totalPotential - c.principal - c.withdrawnInterest

/-- Initialize a new campaign -/
def genesis (goal : Amount) : State :=
  {
    ledger := [],
    campaign := { goal := goal, raised := 0, isClosed := false },
    currentYear := 0
  }

-- Define the various actions or redeemers as individual functions

/-- Contribute to the campaign -/
def contribute  (sender : Addr) (amt : Amount) (st : State): Option State :=
  if st.campaign.isClosed || amt <= 0 || st.ledger.any (λ c => c.addr == sender) then none
  else
    let newContributor := {
      addr := sender,
      principal := amt,
      withdrawnInterest := 0,
      startYear := st.currentYear
    }
    some { st with
      ledger := newContributor :: st.ledger,
      campaign := { st.campaign with raised := st.campaign.raised + amt }
    }

/-- Close the campaign to enable interest or refunds -/
def closeCampaign (st : State) : Option State :=
  some { st with campaign := { st.campaign with isClosed := true } }

/--
  Withdraw interest.
  Allowed any time after the campaign is closed and goal is met.
-/
def withdrawInterest  (sender : Addr) (st : State): Option State := do
  let contributor <- st.ledger.find? (λ contrib => contrib.addr == sender)
  let interest := getAccruedInterest contributor st.campaign st.currentYear
  -- if interest <= 0 then none
  let newLedger := st.ledger.map (λ contrib =>
      if contrib.addr == sender
      then { contrib with withdrawnInterest := contrib.withdrawnInterest + interest }
      else contrib
    )
  return { st with ledger := newLedger }

/--
  Claim refund (principal).
  Allowed only if:
  1. Campaign is closed.
  2. Goal was NOT met.
  3. Vesting period of 3 years has passed since the contribution.
-/
def claimRefund  (sender : Addr) (st : State): Option State := do
  let contributor <- st.ledger.find? (λ contrib => contrib.addr == sender)
  let canRefund := st.campaign.isClosed &&
                   st.campaign.raised < st.campaign.goal &&
                   st.currentYear >= contributor.startYear + 3
  if !canRefund then none
  else
    let newLedger := st.ledger.filter (λ x => x.addr != sender)
    return { st with
      ledger := newLedger,
      campaign := { st.campaign with raised := st.campaign.raised - contributor.principal }
    }

/-- Progress the simulation time -/
def nextYear (st : State) : State :=
  { st with currentYear := st.currentYear + 1 }

/--
  Inductive type representing all possible actions (transitions) in the contract.
  This is useful for verifying properties over sequences of arbitrary actions.
-/
inductive Action where
  | contribute (sender : Addr) (amt : Amount)
  | closeCampaign
  | withdrawInterest (sender : Addr)
  | claimRefund (sender : Addr)
  deriving Repr

/-- contract = Dispatcher function to apply an action/redeemer to a given input state -/
def contract  (st : State) (act : Action) : Option State :=
  match act with
  | .contribute sender amt      => contribute  sender amt st
  | .closeCampaign              => closeCampaign st
  | .withdrawInterest sender    => withdrawInterest sender st
  | .claimRefund sender         => claimRefund sender st

end CrowdfundingWithStaking
