def f(mut x: Int) -> Int:
    try:
        print("try")
        return x^
    finally:
        print("fin")


def main():
    var a: Int = 1
    var g = f(a)
    print("got", g)
    print("arg", a)
    print("end")
