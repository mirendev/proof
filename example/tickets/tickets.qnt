/// Two people buy tickets for a show with one seat left.
module tickets {
  type Page = Choosing | Paying | Done

  val SEATS = 1
  val BUYERS = Set("ann", "bob")

  /// How many tickets are sold.
  var sold: int
  /// The page that each buyer is on.
  var page: str -> Page

  action init = all {
    sold' = 0,
    page' = BUYERS.mapBy(_ => Choosing),
  }

  /// The shop lets a buyer go on to pay if there is a seat.
  action choose(b) = all {
    page.get(b) == Choosing,
    sold < SEATS,
    sold' = sold,
    page' = page.set(b, Paying),
  }

  // ANCHOR: pay
  /// The payment arrives. Without a seat, the buyer gets the money back.
  action pay(b) = all {
    page.get(b) == Paying,

    //goint:mutant a payment does not look for a seat
    //@breaks neverOversold
    //@- if (sold < SEATS) sold + 1 else sold
    //@+ sold + 1
    sold' = if (sold < SEATS) sold + 1 else sold,
    page' = page.set(b, Done),
  }
  // ANCHOR_END: pay

  action step = {
    nondet b = BUYERS.oneOf()
    any { choose(b), pay(b) }
  }

  invariant neverOversold = sold <= SEATS
  observation soldOut = sold == SEATS
}
