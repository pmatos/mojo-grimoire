@fieldwise_init
struct Ticket(Movable):
    var number: Int


def redeem(var ticket: Ticket):
    print("redeemed", ticket.number)


def main():
    var ticket = Ticket(391)
    redeem(ticket^)
    print("again", ticket.number)
