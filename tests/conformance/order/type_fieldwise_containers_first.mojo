@fieldwise_init
struct P(Movable):
    var d: D
    var e: Array[E, 2]
def h():
    var b: Bool = 6
    print(b)

struct D(Movable):
    var x: Nope
struct E(Movable):
    var x: Int
    var x: Int
def main():
    print(1)
