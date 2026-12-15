@fieldwise_init
struct W(Copyable, Movable):
    var x: List[Int]
    var y: List[Int]
    def get(mut self) -> ref [self] List[Int]:
        return self.x
def f(mut a: W) -> ref [a] List[Int]:
    return a.x
def r(ref a: W) -> ref [a] List[Int]:
    return a.x
def g(mut a: List[Int]) -> ref [a] List[Int]:
    return a
def bump(mut a: Int):
    a += 1
def main():
    var w = W([1, 2], [3])
    ref l = f(w)
    ref e = l[0]
    l[0] = 5
    print(e, l[1])
