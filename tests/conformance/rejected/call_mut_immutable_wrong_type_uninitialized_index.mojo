def mu(mut a: Int):
    a += 1

def g(b: List[Bool]):
    var i: Int
    mu(b[i])

def main():
    g([True])
