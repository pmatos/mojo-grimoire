@fieldwise_init
struct R(Movable):
    var a: Array[X1, 2]
    var b: Array[X2, 2]
struct X1(Movable):
    var a: Array[P1, 2]
    var b: Array[P2, 2]
struct X2(Movable):
    var a: Array[P3, 2]
    var b: Array[P4, 2]
def h():
    var b: Bool = 6
    print(b)
struct P1(Movable):
    var i: Int
struct P2(Movable):
    var q: NopeA
struct P3(Movable):
    var i: Int
struct P4(Movable):
    var q: NopeB
def main():
    print(1)
