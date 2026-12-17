@fieldwise_init
struct W(Movable):
    var n: Int


def same(ref w: W) -> ref [w] W:
    return w


def pop(mut l: List[Int]) -> Int:
    l = [0]
    return 0


def main():
    var ws = List[W]()
    ws.append(W(0))
    var xs: List[Int] = [1, 2]
    xs[0][same(ws[pop(xs)]).n] += 1
    print(xs)
