def f() -> List[Int]:
    var ys: List[Int] = [1]
    return List(ys[0:])

def main():
    print(f())
