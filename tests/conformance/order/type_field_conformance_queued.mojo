@fieldwise_init
struct R(Movable):
    var x: Array[X, 2]
    var z: Array[Z, 2]
struct X(Movable):
    var y: Array[Y, 2]
def h():
    var b: Bool = 6
    print(b)
struct Z(Movable):
    var q: Nope
struct Y(Nope2):
    var x: Int
def main():
    print(1)
