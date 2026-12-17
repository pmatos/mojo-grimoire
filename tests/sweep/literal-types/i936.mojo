def inc(x: Int) -> Int:
    return x + 1
def neg(y: Int) -> Int:
    return -y
def boom(x: Int) raises -> Int:
    return x

def main():
    var a = [inc, boom]   # accepted: the literal has boom's raising type
    var b = [inc, neg]    # error: ambiguous merge: left value has type 'def inc(x: Int) thin -> Int' and right value has type 'def neg(y: Int) thin -> Int', and both convert to each other
