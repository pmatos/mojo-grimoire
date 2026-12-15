@fieldwise_init
struct T(Copyable, Movable):
    var v: List[Int]
    def get(ref self, ref o: List[List[Int]]) -> ref [o] List[List[Int]]:
        return o
def idll(ref x: List[List[Int]]) -> ref [x] List[List[Int]]:
    return x
def mutll(mut x: List[List[Int]]) -> ref [x] List[List[Int]]:
    return x
def idl(ref x: List[Int]) -> ref [x] List[Int]:
    return x
def mll(mut q: List[List[Int]]):
    q.append([5])
def gl(mut q: List[List[Int]]) -> Int:
    q.append([1])
    return len(q)
def rd(p: List[Int], q: Int) -> Int:
    return len(p) + q
def main():
    var xs: List[List[Int]] = [[1, 2], [3]]
    var t = T([0])
    ref p = t.get(xs^)
    ref e = p[0]
    mll(xs)
    print(len(e))
