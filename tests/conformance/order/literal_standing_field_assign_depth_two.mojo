def bump(mut x: Int) -> Int:
    x += 1
    return x

def bumpv(mut v: List[List[Int]]) -> List[Int]:
    v[0][0] = 9
    return [5]

@fieldwise_init
struct G(Movable):
    var q: List[List[List[Int]]]

    def __getitem__(self, i: Int) -> List[List[Int]]:
        return self.q[i].copy()

    def __setitem__(mut self, i: Int, var v: List[List[Int]]):
        self.q[i] = v^
def main():
    var x = 1
    var v: List[List[Int]] = [[1]]
    var qq: List[List[List[Int]]] = [[[0]]]
    var g = G([[[0]]])
    var w = G([[[0]]])
    w.q = [[[x]], [[bump(x)]]]
    print(w.q)
