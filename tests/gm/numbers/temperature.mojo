def fahrenheit(celsius: Float64) -> Float64:
    return celsius * 1.8 + 32.0


def main():
    var outside = -7.5
    var inside = 21.25
    print(fahrenheit(outside))
    print(fahrenheit(inside))
    print(fahrenheit(outside) < 32.0)
