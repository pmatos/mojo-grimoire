def mu4(mut a: Int, mut c: Int):
    a += c

def g(b: Bool):
    var z = True
    mu4(b, z)

def main():
    g(True)
