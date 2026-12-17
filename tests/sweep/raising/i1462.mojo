def consume(var x: List[Int]):
    pass

def f(mut x: List[Int]) raises:
    try:
        consume(x^)
        raise "oops"
    except:
        print(x)
        x = [2]

def main() raises:
    var y: List[Int] = [1]
    f(y)
    print(y)
