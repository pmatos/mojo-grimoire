@fieldwise_init
struct W(Movable):
    var q: List[List[Int]]

def bump(mut x: Int) -> Int:
    x += 1
    return x

def r(mut x: Int) -> List[List[Int]]:
    return [[x], [bump(x)]]

def main():
    var x = 1
    var q: List[List[Int]] = []
    var w = W([])
    w.q = [[x], [bump(x)]]
    print(w.q)
