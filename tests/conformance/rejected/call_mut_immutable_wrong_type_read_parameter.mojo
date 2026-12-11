def mu(mut a: Int):
    a += 1

def g(b: Bool):
    mu(b)

def main():
    g(True)
