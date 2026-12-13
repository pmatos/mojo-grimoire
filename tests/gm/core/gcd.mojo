def gcd(var a: Int, var b: Int) -> Int:
    while b != 0:
        var remainder = a % b
        a = b
        b = remainder
    return a


def main():
    var width = 1920
    var height = 1080
    var scale = gcd(width, height)
    print(width // scale, height // scale)
