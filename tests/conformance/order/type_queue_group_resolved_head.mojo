@fieldwise_init
struct R(Movable):
    var a: Array[X1, 2]
    var b: Array[X2, 2]
struct X1(Movable):
    var a: Array[X2, 2]
    var b: Array[P1, 2]
struct X2(Movable):
    var a: Array[P2, 2]
def h():
    var b: Bool = 6
    print(b)
struct P1(Movable):
    var q: NopeP1
struct P2(Movable):
    var q: NopeP2
def main():
    print(1)
