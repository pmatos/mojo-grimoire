def mu(mut a: Int):
    a += 1

def main():
    var xs: List[Bool] = [True, False]
    mu(xs[0])
    print(xs[0])
