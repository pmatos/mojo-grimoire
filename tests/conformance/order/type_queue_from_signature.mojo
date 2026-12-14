def g(x: List[R]):
    pass

@fieldwise_init
struct R(Movable):
    var a: Array[X1, 2]
    var b: Array[X2, 2]

struct X1(Movable):
    var y: Array[Y1, 2]

struct X2(Movable):
    var y: Array[Y2, 2]

@fieldwise_init
struct Y1(Movable):
    var q: Array[Q, 2]

struct Q(Movable):
    var t: Array[T, 2]

def h():
    var b: Bool = 6
    print(b)

struct Y2(Movable):
    var q: Nope

struct T(Movable):
    var x: Int
    var x: Int

def main():
    print(1)
