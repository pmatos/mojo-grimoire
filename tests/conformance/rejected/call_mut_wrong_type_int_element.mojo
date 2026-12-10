def mu(mut a: Bool):
    a = True

def main():
    var xs: List[Int] = [1]
    mu(xs[0])
    print(xs[0])
