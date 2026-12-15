@fieldwise_init
struct P(Copyable, Movable):
    var xs: List[List[Int]]
    var ys: List[Int]
def idll(ref x: List[List[Int]]) -> ref [x] List[List[Int]]:
    return x
def idl(ref x: List[Int]) -> ref [x] List[Int]:
    return x
def mll(mut q: List[List[Int]]):
    q.append([5])
def ml(mut q: List[Int]):
    q.append(5)
def rd(p: List[Int], q: Int) -> Int:
    return len(p) + q
def gl(mut q: List[List[Int]]) -> Int:
    q.append([1])
    return len(q)
def main():
    var xs: List[List[Int]] = [[1, 2], [3]]
    var w = P([[1, 2], [3]], [4])
    ref p = idll(xs^)
    ref e = p[0]
    xs = [[7]]
    print(len(e))
