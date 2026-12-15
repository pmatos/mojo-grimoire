@fieldwise_init
struct R(Movable):
    var a: Array[X1, 2]
struct X1(Movable):
    var a: Array[P1, 2]
    var b: Array[P2, 2]
def h():
    var b: Bool = 6
    print(b)
@fieldwise_init
struct P1(Movable):
    var a: Array[Q1, 2]
struct Q1(Movable):
    var a: Array[Q1c, 2]
struct P2(Movable):
    var a: Array[P2c, 2]
struct Q1c(Movable):
    var a: Array[Q1cc, 2]
struct Q1cc(Movable):
    var q: Nope1
struct P2c(Movable):
    var q: Nope3
def main():
    print(1)
