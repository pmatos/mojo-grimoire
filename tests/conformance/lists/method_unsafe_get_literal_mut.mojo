def inc(mut x: Int):
    x += 1

def main():
    var xs: List[Int] = [1, 2]
    inc(xs.unsafe_get([0]))
    print(xs[0])
