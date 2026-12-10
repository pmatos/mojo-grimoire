def mu(mut a: Int):
    a += 1

def g(b: List[Bool]):
    mu(b[0])

def main():
    g([True])
