def main():
    var xs: List[Int] = [1]
    ref y = xs

    def f() {var y^}:
        print("f")

    f()
    print(ys)
