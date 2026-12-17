struct W(Movable):
    var n: Int
    var id: Int

    def __init__(out self, id: Int):
        self.n = 0
        self.id = id

    def __deinit__(deinit self):
        print("del", self.id)

struct G(Movable):
    var n: Int

    def __init__(out self):
        self.n = 5

    def __getitem__(ref self, i: Int) -> ref [self] Int:
        return self.n

struct GL(Movable):
    var xs: List[Int]

    def __init__(out self):
        self.xs = [0, 0]

    def __getitem__(ref self, i: Int) -> ref [self] List[Int]:
        return self.xs

def same(ref g: G) -> ref [g] G:
    return g

def sgl(ref g: GL) -> ref [g] GL:
    return g

def num(ref w: W) -> ref [w] Int:
    return w.n

def rd(w: W) -> Int:
    print("rd", w.id)
    return 1

def low(mut ys: List[Int]) -> Int:
    ys.append(5)
    return 5

def lowg(mut g: GL) -> Int:
    g.xs.append(5)
    return 5

def lowi(mut g: GL) -> Int:
    g.xs.append(5)
    return 0

def main():
    var g = G()
    var ys: List[Int] = [0, 0]
    ref r = ys[0]
    same(g)[0][r] += low(ys)
    print("end")
