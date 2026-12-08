def g(mut x: List[Int]) -> Int:
    x.append(2)
    return len(x)
def f(ref w: List[Int]):
    var n = g(w)
    print(n)
def main():
    var w: List[Int] = [1]
    f(w)
