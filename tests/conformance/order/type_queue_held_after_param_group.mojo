struct R(Movable):
    var i: Int
    def __init__(out self, p0: List[X1]):
        self.i = 1

struct X1(Movable):
    var a: Array[P1, 2]
    var b: Array[P2, 2]

def h():
    var b: Bool = 6
    print(b)

struct P1(Movable):
    var a: Array[Q1, 2]
    def __init__(out self, w: List[W]):
        pass

struct P2(Movable):
    var a: Array[Q2, 2]

struct W(Movable):
    var a: Array[V1, 2]
    var b: Array[V2, 2]

struct Q1(Movable):
    var i: Int

struct Q2(Movable):
    var q: NopeQ2

struct V1(Movable):
    var i: Int

struct V2(Movable):
    var q: NopeV2

def main():
    print(1)
