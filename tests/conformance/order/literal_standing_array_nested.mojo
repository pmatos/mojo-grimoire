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
    var a: Array[List[Int], 2] = [[x], [bump(x)]]; print(a[0], a[1])
