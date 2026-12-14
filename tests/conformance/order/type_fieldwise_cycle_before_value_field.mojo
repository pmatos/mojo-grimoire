@fieldwise_init
struct P(Movable):
    var h: Array[P, 2]
    var d: D
def h():
    var b: Bool = 6
    print(b)

struct D(Movable):
    var x: Nope
def main():
    print(1)
