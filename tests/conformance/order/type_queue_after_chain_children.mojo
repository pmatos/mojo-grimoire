struct R(Movable):
    var v: Array[V, 2]
    var z: Array[Z, 2]
@fieldwise_init
struct V(Movable):
    var x: Array[X, 2]
struct X(Movable):
    var y: Array[Y, 2]
struct Y(Movable):
    var w: Array[W, 2]
def h():
    var b: Bool = 6
    print(b)
struct Z(Movable):
    var q: Nope
struct W(Movable):
    var x: Int
    var x: Int
def main():
    print(1)
