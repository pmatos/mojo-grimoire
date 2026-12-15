struct R(Movable):
    var m0: List[List[M0]]
    var m1: List[List[M1]]

struct M0(Movable):
    var f0: Array[L3, 2]
    var f1: Array[L1, 2]
    def __init__(out self, w: List[WM0]):
        pass

struct M1(Movable):
    var f0: List[L4]
    var f1: List[L5]
    var f2: Array[L0, 2]
    def __init__(out self, w: List[WM1]):
        pass

struct GL10(Movable):
    var q: NopeGL10

struct L3(Movable):
    var i: Int

struct L1(Movable):
    var c0: Array[GL10, 2]

struct VM00(Movable):
    var i: Int

struct L2(Movable):
    var q: NopeL2

struct L4(Movable):
    var i: Int

struct L5(Movable):
    var c0: Array[GL50, 2]

struct VM10(Movable):
    var i: Int

struct VM01(Movable):
    var q: NopeVM01

struct GL50(Movable):
    var i: Int

struct VM11(Movable):
    var q: NopeVM11

struct L0(Movable):
    var i: Int

def h():
    var b: Bool = 6
    print(b)


struct WM1(Movable):
    var v0: Array[VM10, 2]
    var v1: Array[VM11, 2]

struct WM0(Movable):
    var v0: Array[VM00, 2]
    var v1: Array[VM01, 2]

def main():
    print(1)
