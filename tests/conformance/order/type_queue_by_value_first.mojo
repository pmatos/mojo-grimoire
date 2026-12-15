struct R(Movable):
    var v: Array[V, 2]
@fieldwise_init
struct V(Movable):
    var x: Array[X, 2]
    var b: B
struct X(Movable):
    var y: Array[Y, 2]
def h():
    var b: Bool = 6
    print(b)
struct Y(Movable):
    var x: Int
    var x: Int
struct B(Movable):
    var q: Nope
def main():
    print(1)
