def mu(mut a: Int):
    a += 1

def g(b: Bool):
    mu(b)
    nope = 1

def main():
    g(True)
