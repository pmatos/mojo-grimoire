struct M(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, mut xs: List[Int]) -> Int:
        xs.append(1)
        return 0
    def __setitem__(mut self, mut xs: List[Int], v: Int):
        self.a = v

def main():
    var m = M()
    var xs: List[Int] = [3]
    var ys = List[Int]([m[xs], xs[0]]); print(len(ys))
    print(len(xs))
