@fieldwise_init
struct R(Movable):
    var x: Array[X, 2]
struct X(Movable):
    var y: Array[Y, 2]
    var q: Array[Q, 2]
def h():
    var b: Bool = 6
    print(b)
struct Y(Movable):
    var w: Array[W, 2]
struct Q(Movable):
    var q: NopeQ
struct W(Movable):
    var q: NopeW
def main():
    print(1)
