@fieldwise_init
struct D(Movable, Copyable):
    var v: Int

def bump(mut d: D) -> Int:
    d.v += 1
    print("bump", d.v)
    return d.v

def peek(d: D) -> Int:
    print("peek", d.v)
    return d.v

def take(var d: D, a: Int):
    print("take", d.v, a)

def take2(a: Int, var d: D):
    print("take2", d.v, a)

def eat(var d: D) -> Int:
    print("eat", d.v)
    return d.v

def takeL(var xs: List[Int], a: Int):
    print("takeL", len(xs), a)

def grow(mut xs: List[Int]) -> Int:
    xs.append(1)
    return len(xs)

def main():
    var d = D(1)
    take(d^, eat(d^))
