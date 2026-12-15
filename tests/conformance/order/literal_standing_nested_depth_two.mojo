def bump(mut x: Int) -> Int:
    x += 1
    return x

def f(a: List[Int], b: Int):
    print(a, b)

def g(a: List[List[Int]]):
    print(a)

def h(a: Int, b: Int):
    print(a, b)

def main():
    var x = 1
    var q: List[List[List[Int]]] = [[[x]], [[bump(x)]]]; print(q)
