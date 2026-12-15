@fieldwise_init
struct W(Movable):
    var q: List[List[Int]]

def take(var b: List[Int]) -> List[Int]:
    return b^

def bump_element(mut v: Array[List[Int], 1]) -> List[Int]:
    return v[0].copy()

def g(a: List[List[Int]]):
    print(a)

def main():
    var t: List[Int] = [1]
    var v: Array[List[Int], 1] = [[1]]
    var q: List[List[Int]] = [[t[0]], take(t^)]
    print(q)
