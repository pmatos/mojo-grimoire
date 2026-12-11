def refarray(var a: Array[Int, 2]) -> ref [a] Int:
    return a[1]

def main():
    var a: Array[Int, 2] = [1,2]
    ref r = refarray(a^)
    a = [3,4]
    print(r)
