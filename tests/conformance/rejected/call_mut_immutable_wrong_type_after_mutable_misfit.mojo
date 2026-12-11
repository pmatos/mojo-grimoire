def mu4(mut a: Int, mut c: Int):
    a += c

def g(b: Bool):
    var z = True
    mu4(z, b)

def main():
    g(True)
